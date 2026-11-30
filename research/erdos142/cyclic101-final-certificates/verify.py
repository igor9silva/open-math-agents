#!/usr/bin/env python3
"""Verify a pinned Lean source closure in a fresh directory, with bounded parallelism."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import argparse
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys
from urllib.request import urlopen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="built formal-conjectures checkout at 9097e2f")
    parser.add_argument("--community-sources", type=Path, help="directory of pinned external Lean sources")
    parser.add_argument("--jobs", type=int, default=1, help="maximum number of simultaneous module checks")
    parser.add_argument("--endpoint", action="append", help="rebuild this theorem module and its dependencies")
    parser.add_argument("--cli-replay", action="store_true", help="use the leanchecker command-line prefix search")
    parser.add_argument("--positive-forest",type=Path,help="check all 564 specified positive words")
    parser.add_argument("--window-induction",nargs=4,metavar=("PROFILE","CERTS","THROUGH","OUTPUT"))
    parser.add_argument("--window-case",type=Path,nargs=3,metavar=("JSON","CNF","LRAT"))
    parser.add_argument("--starting-bitmap",type=Path,help="compare all bits to the formal root predicate")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root = Path(__file__).resolve().parent
    project = args.project.resolve()
    pins={
        "lake-manifest.json":"c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
        "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean":"62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3",
        "FormalConjectures/ErdosProblems/142.lean":"7ed339a865dc0d03894b67915c8215c2a02286221f2f5eac79e43ad7d6b22de5"}
    for path, digest in pins.items():
        if hashlib.sha256((project/path).read_bytes()).hexdigest()!=digest:
            raise SystemExit("formal-conjectures source mismatch: "+path)
    if (project/".git").exists():
        rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=project,text=True).strip()
        if rev!="9097e2f90e66d2f6244209cb1c07f7120d17ec53":
            raise SystemExit("use formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53")
    rows = [line.split("\t") for line in (root/"modules.tsv").read_text().splitlines()]
    names = {r[0] for r in rows}
    if len(names) != len(rows):
        raise ValueError("duplicate module name in manifest")
    if args.endpoint and not set(args.endpoint) <= names:
        parser.error("unknown endpoint in the source manifest")
    if (project/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise SystemExit("Lean 4.33.1 is required")
    deps = {}
    with tempfile.TemporaryDirectory(prefix="erdos142-replay-") as fresh:
        build = Path(fresh)
        for name, digest, origin in rows:
            dest = build/(name+".lean")
            if origin == "local":
                shutil.copyfile(root/"lean"/dest.name, dest)
            elif args.community_sources is not None:
                shutil.copyfile(args.community_sources/dest.name, dest)
            else:
                with urlopen(origin,timeout=60) as response:
                    dest.write_bytes(response.read())
            if hashlib.sha256(dest.read_bytes()).hexdigest() != digest:
                raise ValueError("source hash mismatch for "+name)
            imports = re.findall(r"^(?:public |private )?import ([A-Za-z0-9_.]+)\s*$",
                                 dest.read_text(),re.MULTILINE)
            deps[name] = set(imports) & names
        selected=set()
        def select(module):
            if module in selected:
                return
            selected.add(module)
            for child in deps[module]:
                select(child)
        for module in args.endpoint or names:
            select(module)
        deps={n:d for n,d in deps.items() if n in selected}
        inherited = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=project,text=True).strip()
        env = {**os.environ,"LEAN_PATH":str(build)+os.pathsep+inherited}
        bins = {tool:subprocess.check_output(["lake","env","which",tool],cwd=project,text=True).strip()
                for tool in ("lean","leanchecker")}
        def verify(name):
            options = [bins["lean"],"-j","1","-D","Elab.async=false","-M","7500","-R",str(build),
                       "-o",str(build/(name+".olean")),str(build/(name+".lean"))]
            outputs = []
            replay=([bins["leanchecker"],"-v",name] if args.cli_replay else
                    [bins["lean"],"-j","1",str(root/"replay_exact.lean")])
            for cmd in [options,replay]:
                proc = subprocess.run(cmd,cwd=project,env={**env,"ERDOS142_REPLAY_MODULE":name},text=True,
                                      stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                outputs.append(proc.stdout)
                if proc.returncode or "sorryAx" in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
                    raise RuntimeError(name+"\n"+"".join(outputs))
            if "replaying "+name+"\n" not in outputs[-1]:
                raise RuntimeError("missing replay confirmation for "+name)
            return "".join(outputs)
        graph = TopologicalSorter(deps)
        graph.prepare()
        pending = []
        running = {}
        completed = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while graph.is_active():
                pending.extend(graph.get_ready())
                while len(running)<args.jobs and pending:
                    name = pending.pop(0)
                    running[pool.submit(verify,name)] = name
                finished,_ = wait(running,return_when=FIRST_COMPLETED)
                for task in finished:
                    name = running.pop(task)
                    print(task.result(),end="",flush=True)
                    completed += 1
                    print(f"Verified {completed}/{len(selected)} {name}",flush=True)
                    graph.done(name)
        commands=[(args.positive_forest,"FechoDasFatiasAfins101","CheckPositiveWords101.lean"),
                  (args.starting_bitmap,"CatalogoDoNonoQuarto101","CheckStartingWords101.lean"),
                  (args.window_case,"CapacidadePorCNFDeJanela","CheckWindowCase.lean")]
        if args.window_induction:
            if "CapacidadePorCNFDeJanela" not in selected: raise ValueError("the joint reader requires CapacidadePorCNFDeJanela")
            profile,certs,through,output=args.window_induction
            subprocess.run([sys.executable,root/"bridge_replay.py","99",Path(profile).resolve(),
                            Path(certs).resolve(),Path(output).resolve(),"--upto",str(int(through)),
                            "--runner",bins["lean"],"-j","1","--run",root/"CheckWindowCase.lean"],
                           cwd=project,env=env,check=True)
        for files, module, reader in commands:
            if files:
                if module not in selected: raise ValueError("the reader requires "+module)
                paths=files if isinstance(files,list) else [files]
                subprocess.run([bins["lean"],"-j","1","--run",root/reader,*[p.resolve() for p in paths]],
                               cwd=project,env=env,check=True)
    print(f"Compiled and independently replayed all {len(selected)} modules.",flush=True)

if __name__ == "__main__":
    main()
