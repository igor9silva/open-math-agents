"""Rebuild the cyclic and interval certificates and replay every module in the Lean kernel."""
import argparse
from concurrent.futures import FIRST_COMPLETED,ThreadPoolExecutor,wait
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

from prepare_lean import prepare

ROOT=Path(__file__).resolve().parent
MATHLIB="0df444a360eaa60ab8c11dca51a86af692955474"
CORE={"TwoRows":[],"TwoRowsField":[],"ParallelTriples101":[],"IntervalTriples":[],
      "IntervalColoring":["IntervalTriples"],"IntervalWitnesses":["IntervalTriples"],
      "EndpointClasses":["IntervalColoring","IntervalWitnesses"],
      "SlidingTriples":["AllIntervalBounds"],"BalancedCyclicWindows":[],
      "CyclicNineCore":["ParallelTriples101","BalancedCyclicWindows"],
      "CyclicNineNormalization":["CyclicNineCore"],"OrbitCounts":["CyclicNineNormalization"],
      "CyclicNineSharp":["OrbitCounts","NineProofComplete"],
      "EightColoring":["CyclicNineNormalization"],"EightNormalization":["EightColoring"],
      "ExactFrontier":["EightNormalization","CyclicNineSharp"],
      "SharpProfile":["ExactFrontier","EightComplete"]}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("project",type=Path,help="built Lake project with the pinned Mathlib")
    p.add_argument("output",type=Path,help="parent for a fresh build directory")
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--memory-mb",type=int,default=14000)
    a=p.parse_args()
    project=a.project.resolve()
    if a.jobs<1 or a.memory_mb<1:
        p.error("positive resource settings required")
    if (project/"lean-toolchain").read_text().strip()!="leanprover/lean4:v4.33.1":
        raise ValueError("the manuscript uses Lean 4.33.1")
    packages=json.loads((project/"lake-manifest.json").read_text())["packages"]
    if not any(pkg["name"]=="mathlib" and pkg.get("rev")==MATHLIB for pkg in packages):
        raise ValueError("Mathlib revision mismatch")
    a.output.mkdir(parents=True,exist_ok=True)
    build=Path(tempfile.mkdtemp(prefix="kernel-",dir=a.output.resolve()))
    source,objects=build/"lean",build/"objects"
    objects.mkdir()
    print("Fresh kernel build:",build,flush=True)
    schedule=prepare(source)
    for name in CORE:
        shutil.copyfile(ROOT/(name+".lean"),source/(name+".lean"))
    graph={**CORE,**schedule}
    for name in schedule:
        if not graph[name]:graph[name]=["IntervalColoring"]
    env=os.environ.copy()
    env.pop("LEAN_PATH",None)
    paths=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=project,env=env,text=True).strip()
    lean=subprocess.check_output(["lake","env","which","lean"],cwd=project,env=env,text=True).strip()
    env["LEAN_PATH"]=str(objects)+os.pathsep+paths
    script=ROOT/"ReplayModule.lean"

    def check(name):
        log=objects/(name+".log")
        src=source/(name+".lean")
        with log.open("w") as out:
            for cmd in ([lean,"-j","1","-D","Elab.async=false","-M",str(a.memory_mb),"-R",source,
                         "-o",objects/(name+".olean"),src],[lean,"-j","1",script]):
                subprocess.run(cmd,cwd=project,env={**env,"ERDOS142_REPLAY_MODULE":name},
                               stdout=out,stderr=subprocess.STDOUT,check=True)
        report=log.read_text()
        if "replaying "+name+"\n" not in report or any(bad in report for bad in
            ("error:", "sorryAx", "ofReduceBool", "uses 'sorry'", "memory_exception")):
            raise RuntimeError(f"unverified {name}: {log}")
        return hashlib.sha256(src.read_bytes()).hexdigest()

    done,active={},{}
    start=monotonic()
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while len(done)<len(graph):
            busy=set(active.values())
            ready=[n for n,deps in graph.items() if n not in done and n not in busy and all(d in done for d in deps)]
            for name in ready[:a.jobs-len(active)]:active[pool.submit(check,name)]=name
            if not active:raise RuntimeError("unresolved imports")
            finished,_=wait(active,return_when=FIRST_COMPLETED)
            for future in finished:
                name=active.pop(future)
                done[name]=future.result()
                if name in CORE or len(done)%10==0 or name in ("AllIntervalBounds","SharpIntervalClassification"):
                    print(f"{len(done)}/{len(graph)} {name} {monotonic()-start:.1f}s",flush=True)
    (build/"verified-sources.tsv").write_text("".join(n+"\t"+done[n]+"\n" for n in sorted(done)))
    print("Replayed",len(done),"modules, including the fixed-step profile, its nine-start equality cases and the sharp integer intervals.",flush=True)


if __name__=="__main__":
    main()
