"""Rebuild the exact integer interval certificate and generate its Lean proof modules."""
import argparse
import json
from pathlib import Path
from interval_colors import build,count
from prepare_endpoints import prepare_endpoints
from prepare_nine import prepare_nine
from prepare_eight import generate as prepare_eight

PRELUDE = ["open ParallelTriples.Interval", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000"]


def save(path, lines):
    path.write_text("\n".join(lines)+"\n")


def certs(width,s,k,tree,out):
    prefix=f"IntervalW{width}S{s:02}"
    units,parts=[],[]
    visible={}
    size=0

    def flush():
        nonlocal size
        if parts:
            name=prefix+f"Part{len(units):03}"
            save(out/(name+".lean"),["import IntervalColoring",f"namespace {name}",*PRELUDE,*parts,f"end {name}"])
            units.append(name)
            parts.clear()
            size=0

    def subterm(t,fixed):
        if isinstance(t,list):
            groups=[[v] for v in fixed]+[[x for x in range(width-2*s) if c>>x&1] for c in t]
            return "(.leaf "+str(groups)+")"
        x=t["x"]
        return f'(.split {x} {subterm(t["yes"],fixed+(x,))} {subterm(t["no"],fixed)})'

    def walk(t,fixed,w,z):
        nonlocal size
        n=count(t)
        if n<=24:
            if size+n>72:
                flush()
            name=prefix+f"Part{len(units):03}"
            entry="piece"+str(len(visible))
            visible[entry]=name
            parts.extend([f"private def t{entry} : Decision := "+subterm(t,fixed),
                          f"theorem {entry} : Bound {width} {s} {k} {w} {z} := checkedTree t{entry} (by decide +kernel)"])
            size+=n
            return f"{name}.{entry}"
        x=t["x"]
        run=(1 | (1<<s) | (1<<(2*s)))<<x
        yes=walk(t["yes"],fixed+(x,),w|run,z)
        no=walk(t["no"],fixed,w,z|(1<<x))
        return f"(split_bound {w} {z} {x} {yes} {no})"
    proof=walk(tree,(),0,0)
    flush()
    save(out/(prefix+".lean"),[*("import "+u for u in units),f"namespace {prefix}",*PRELUDE,
         f"theorem bound : Bound {width} {s} {k} 0 0 := {proof}",
         "#print axioms bound",f"end {prefix}"])
    return units,prefix


def prepare(out):
    out.mkdir(parents=True,exist_ok=True)
    schedule={}
    names=[]
    text=[]
    for k,w in [(8,45),(9,54)]:
        info=[]
        for s in range(1,(w+1)//2):
            units,name=certs(w,s,k,build(w,s,k),out)
            for u in units: schedule[u]=[]
            schedule[name]=units
            names.append(name)
            info.append((s,name))
        text.extend([f"theorem bound{w} (s : ℕ) (pos : 0 < s) {{A : Finset ℕ}} (safe : Free A) :",
                     f"    (startSet {w} s A).card < {k} := by",
                     f"  by_cases small : s ≤ {(w-1)//2}","  · interval_cases s <;> first",
                     "    | omega",*(f"    | exact interval_bound {name}.bound safe" for _,name in info),
                     f"  · simp [startSet,show {w}-2*s = 0 by omega]","#print axioms bound"+str(w)])
    last="AllIntervalBounds"
    save(out/(last+".lean"),[*("import "+n for n in names),"namespace ParallelTriples.Interval",
         *PRELUDE,*text,"end ParallelTriples.Interval"])
    schedule[last]=names
    schedule.update(prepare_endpoints(out))
    schedule.update(prepare_nine(out))
    tree = Path(__file__).resolve().parent / "data/eight-tree.txt"
    schedule.update(prepare_eight(tree, out))
    return schedule


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--schedule",type=Path,required=True)
    a=p.parse_args()
    result=prepare(a.out)
    a.schedule.write_text(json.dumps(result,indent=2)+"\n")
    print(len(result),"generated modules",flush=True)
