"""Reconstruct every point or run incompatibility, then partition the seven-start certificate."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

N = 101
FIELD = (1 << N) - 1
RUN = [sum(1 << ((x+j) % N) for j in range(3)) for x in range(N)]
ROOT = Path(__file__).resolve().parent

def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def obstruction(w):
    repeated = w | (w << N) | (w << (2*N))
    for d in range(1,51):
        pairs = repeated & (repeated >> d)
        starts = pairs & (pairs >> (2*d)) & FIELD
        if starts:
            a = (starts & -starts).bit_length() - 1
            if not all(w >> ((a+j*d) % N) & 1 for j in range(4)):
                raise ValueError("invalid obstruction")
            return a*128+d
    raise ValueError(f"unwitnessed incompatibility in {w:x}")

@dataclass
class Node:
    term: str
    population: int
    w: int
    z: int
    v: int
    kind: str = ""
    pos: int = 0
    yes: object = None
    no: object = None

def parse(lines,fixed,w,z,v):
    row=next(lines).split()
    if row[0] in ("B","Q"):
        x=int(row[1])
        if not 0<=x<N:raise ValueError("split position")
        if row[0]=="B":
            yes=parse(lines,fixed|1<<x,w|RUN[x],z,v)
            no=parse(lines,fixed,w,z|1<<x,v)
            kind="run"
        else:
            yes=parse(lines,fixed,w|1<<x,z,v)
            no=parse(lines,fixed,w,z,v|1<<x)
            kind="point"
        return Node("",yes.population+no.population,w,z,v,kind,x,yes,no)
    if row[0]=="L":
        width,k=map(int,row[1:3])
        if not 1<=width<=N or 101*(k-1)>=7*width:raise ValueError("prefix quota")
        domain=(1<<width)-1
        singles=fixed&domain
        blocked=z
        masks=[int(c,16) for c in row[3:]]
        unit=RUN
        leaf=".runs "+str(width)
    elif row[0]=="P":
        width,k=N,32
        domain=FIELD
        singles=w
        blocked=v
        masks=[int(c,16) for c in row[1:]]
        unit=[1<<x for x in range(N)]
        leaf=".points"
    else:raise ValueError(row)
    groups=[[x] for x in members(singles)] + [list(members(c)) for c in masks]
    if len(groups)>=k or any(c&~domain or c&singles for c in masks):
        raise ValueError("invalid palette")
    cover=sum(1<<x for g in groups for x in g)
    if cover.bit_count()!=sum(map(len,groups)):raise ValueError("overlapping groups")
    orphan=sum(obstruction(w|unit[x])<<(14*x) for x in members(domain&~(blocked|cover)))
    cert=[]
    for group in groups:
        m=len(group)
        packed=sum(obstruction(w|unit[x]|unit[y])<<(14*(i*m+j)) for i,x in enumerate(group)
                   for j,y in enumerate(group) if i<j)
        cert.append(f"⟨{group},0x{packed:x}⟩")
    return Node(f"({leaf} 0x{orphan:x} ["+",".join(cert)+"])",1,w,z,v)

def raw(t):
    if not t.kind:return t.term
    return f"(.{t.kind} {t.pos} {raw(t.yes)} {raw(t.no)})"

def generate(tree,out):
    out.mkdir(parents=True,exist_ok=True)
    with tree.open() as stream:
        t=parse(stream,1,7,0,0)
        if next(stream,None) is not None:raise ValueError("unexpected data at end")
    if t.population!=150707:raise ValueError(f"unexpected tree size {t.population}")
    graph={}
    prelude=["open ParallelTriples.CyclicSeven","set_option maxHeartbeats 0","set_option maxRecDepth 200000"]
    batch=[]
    num_batch=num_part=0
    def save(name,lines,deps):
        graph[name]=list(deps)
        (out/(name+".lean")).write_text("\n".join([*("import "+s for s in deps),*prelude,*lines])+"\n")
    def flush():
        nonlocal num_batch
        if batch:
            save(f"SevenBatch{num_batch:03}",batch,["SevenColoring"])
            num_batch+=1
            batch.clear()
    def expr(n):
        nonlocal num_part
        if n.population<=24:
            part=f"SevenPart{num_part:04}"
            module=f"SevenBatch{num_batch:03}"
            num_part+=1
            batch.extend(["namespace "+part,"private def data : Cert := "+raw(n),
                f"theorem result : Required 0x{n.w:x} 0x{n.z:x} 0x{n.v:x} := sound data (by decide +kernel)",
                "#print axioms result","end "+part])
            if num_part%6==0:flush()
            return part+".result",{module}
        left,deps=expr(n.yes)
        right,more=expr(n.no)
        split="splitRun" if n.kind=="run" else "splitPoint"
        return f"({split} 0x{n.w:x} 0x{n.z:x} 0x{n.v:x} {n.pos} {left} {right})",deps|more
    step=0
    def upper(n):
        nonlocal step
        if n.population<=1200:
            e,deps=expr(n)
            name=f"SevenAssembly{step:03}";step+=1
            save(name,["namespace "+name,f"theorem result : Required 0x{n.w:x} 0x{n.z:x} 0x{n.v:x} := {e}","#print axioms result","end "+name],sorted(deps))
            return name+".result",{name}
        l,deps=upper(n.yes);r,more=upper(n.no)
        split="splitRun" if n.kind=="run" else "splitPoint"
        return f"({split} 0x{n.w:x} 0x{n.z:x} 0x{n.v:x} {n.pos} {l} {r})",deps|more
    proof,deps=upper(t)
    flush()
    save("SevenComplete",["namespace ParallelTriples.CyclicSeven","theorem certified : Required 7 0 0 := "+proof,"#print axioms certified","end ParallelTriples.CyclicSeven"],sorted(deps))
    print("tree",sha256(tree.read_bytes()).hexdigest(),"leaves",t.population,"batches",num_batch,"assemblies",step,flush=True)
    return graph

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("tree",type=Path);p.add_argument("destination",type=Path)
    a=p.parse_args()
    graph=generate(a.tree,a.destination)
    (a.destination.parent/"schedule.json").write_text(json.dumps(graph,indent=2)+"\n")
