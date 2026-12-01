"""Generate witnessed cyclic obstructions and independently check every reported coloring."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import subprocess

N=101
ALL=(1<<N)-1
RUN=[sum(1<<((x+j)%N) for j in range(3)) for x in range(N)]
ROOT=Path(__file__).resolve().parent


def members(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b


def obstruction(w):
    # The least positive difference up to reversal and the least matching origin.
    repeated=w | (w<<N) | (w<<(2*N))
    for d in range(1,51):
        pair=repeated & (repeated>>d)
        starts=pair & (pair>>(2*d)) & ALL
        if starts:
            a=(starts&-starts).bit_length()-1
            assert all(w>>((a+i*d)%N)&1 for i in range(4))
            return a*128+d
    raise ValueError(f"no four-term progression in alleged conflict {w:x}")


@dataclass
class Node:
    term: str
    leaves: int
    occupied: int
    excluded: int
    split: int|None=None
    yes: object=None
    no: object=None


def parse(lines,fixed,w,z):
    row=next(lines).split()
    if row[0]=="B":
        x=int(row[1])
        yes=parse(lines,fixed|1<<x,w|RUN[x],z)
        no=parse(lines,fixed,w,z|1<<x)
        return Node("",yes.leaves+no.leaves,w,z,x,yes,no)
    if row[0]=="M":
        if int(row[1],16)!=fixed:raise ValueError("model path mismatch")
        cert=sum(obstruction(w|1<<x)<<(14*x) for x in members(ALL^w))
        return Node(f"(.model 0x{cert:x})",1,w,z)
    if row[0]!="L":raise ValueError(row)
    width,k=map(int,row[1:3])
    domain=(1<<width)-1
    colors=[[x] for x in members(fixed&domain)]
    colors += [list(members(int(c,16))) for c in row[3:]]
    if width>101 or not (len(colors)<k and 101*(k-1)<9*width):raise ValueError("bad prefix bound")
    covered=sum(1<<x for g in colors for x in g)
    if sum(map(len,colors))!=covered.bit_count():raise ValueError("overlapping color classes")
    singles=sum(obstruction(w|RUN[x])<<(14*x) for x in members(domain&~(z|covered)))
    out=[]
    for group in colors:
        m=len(group)
        pair=sum(obstruction(w|RUN[x]|RUN[y])<<(14*(i*m+j)) for i,x in enumerate(group)
                 for j,y in enumerate(group) if i<j)
        out.append(f"⟨{group},0x{pair:x}⟩")
    return Node(f"(.leaf {width} 0x{singles:x} ["+",".join(out)+"])",1,w,z)


def subterm(t):
    if t.split is None: return t.term
    return f"(.branch {t.split} {subterm(t.yes)} {subterm(t.no)})"


def prepare(source,tree,limit=24):
    source.mkdir(parents=True,exist_ok=True)
    lines=iter(tree.read_text().splitlines())
    t=parse(lines,1,7,0)
    if next(lines,None) is not None:raise ValueError("trailing data")
    units=[]
    batch=[]
    part_count=0
    preamble=["open ParallelTriples.CyclicNine","set_option maxHeartbeats 0","set_option maxRecDepth 200000"]
    def flush():
        if not batch:return
        name=f"NineBatch{len(units):03}"
        (source/(name+".lean")).write_text("\n".join(["import CyclicNineCore",*preamble,*batch])+"\n")
        units.append(name)
        batch.clear()
    def divide(n):
        nonlocal part_count
        if n.leaves<=limit:
            name=f"NinePart{part_count:03}"
            part_count+=1
            batch.extend([f"namespace {name}","private def t : Tree := "+subterm(n),
                          f"theorem result : Result 0x{n.occupied:x} 0x{n.excluded:x} := sound t (by decide +kernel)",
                          "#print axioms result","end "+name])
            if part_count%6==0:flush()
            return name+".result"
        return f"(split 0x{n.occupied:x} 0x{n.excluded:x} {n.split} {divide(n.yes)} {divide(n.no)})"
    proof=divide(t)
    flush()
    (source/"NineProofComplete.lean").write_text("\n".join([*("import "+s for s in units),
         "namespace ParallelTriples.CyclicNine",*preamble,f"theorem certified : Result 7 0 := {proof}",
         "#print axioms certified","end ParallelTriples.CyclicNine"])+"\n")
    return units


EXPECTED = "b45bdf1ec2ce38861e9bae20fc688c6f2bc225cd1d5be3610c19b19786c20d05"


def prepare_nine(source):
    work = source.parent/"nine-search"
    work.mkdir(parents=True,exist_ok=True)
    subprocess.run(["c++","-O3","-std=c++17",ROOT/"nine-producer.cpp","-o",work/"produce"],check=True)
    tree = work/"tree.txt"
    summary = subprocess.check_output([work/"produce",tree])
    if sha256(tree.read_bytes()).hexdigest()!=EXPECTED:
        raise ValueError("the regenerated nine-start tree differs from the certificate")
    if summary!=(ROOT/"data/balanced-nine-search.txt").read_bytes():
        raise ValueError("the regenerated nine-start search totals differ")
    units = prepare(source,tree)
    return {**{name:["CyclicNineCore"] for name in units},"NineProofComplete":units}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    args=parser.parse_args()
    result=prepare_nine(args.source)
    print("Regenerated the nine-start forest and",len(result),"Lean modules.")
