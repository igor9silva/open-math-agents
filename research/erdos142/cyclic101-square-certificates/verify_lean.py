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
import sys
import tempfile
from urllib.request import urlopen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="built formal-conjectures checkout at 9097e2f")
    parser.add_argument("--community-sources", type=Path, help="directory of pinned external Lean sources")
    parser.add_argument("--jobs", type=int, default=1, help="maximum number of simultaneous module checks")
    parser.add_argument("--endpoint", action="append", help="rebuild this theorem module and its dependencies")
    parser.add_argument("--cli-replay", action="store_true", help="use the leanchecker command-line prefix search")
    parser.add_argument("--search", choices=("22","23","24","25"),
                        help="generate and check search certificates after compiling their Lean dependencies")
    parser.add_argument("--lanes", type=int, choices=range(1,9), default=3,
                        help="number of certificate streams for the quartic or full search")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root = Path(__file__).resolve().parent
    project = args.project.resolve()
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
            if origin == "generated":
                deps[name] = {"LiteraisDeCertificados101", "ExtensoesDeUmNucleo101", "PassosEmQuatroGrupos101"}
                continue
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
        targets=set(args.endpoint or ([] if args.search else names))
        if args.search:
            targets.update(("RodadasComCache101","CoberturaDeQuadradosExecutavel","CoberturaDosVinteEDoisQuadrados"))
        for module in targets:
            select(module)
        generated = [(n,h) for n,h,origin in rows if n in selected and origin=="generated"]
        if generated:
            subprocess.run([sys.executable,str(root/"templates"/"generate_certificates.py"),
                            "--output",str(build)],check=True)
            for n,h in generated:
                src = build/(n+".lean")
                if hashlib.sha256(src.read_bytes()).hexdigest() != h:
                    raise ValueError("regenerated source hash mismatch for "+n)
                actual = set(re.findall(r"^(?:public |private )?import ([A-Za-z0-9_.]+)\s*$",
                                        src.read_text(),re.MULTILINE))
                if actual != deps[n]:
                    raise ValueError("unexpected imports for "+n)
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
        print(f"Compiled and independently replayed all {len(selected)} modules.",flush=True)
        if args.search:
            from stream_search import run_search
            run_search(root,build,project,bins["lean"],env,args.search,args.lanes)

if __name__ == "__main__":
    main()
