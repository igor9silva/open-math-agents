"""Read positive-core proof trees in bounded memory and check their geometry."""
import argparse
import json
import mmap
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
from geometry import FIELD,check_geometry

ROOT=re.compile(rb"\[([0-9]+),")
WORD=rb'"([0-9a-f]{1,26})"'
NODE=re.compile(rb'\[(?:([0-9]{1,3}),|"E",'+WORD+rb'\]|"G",'+b",".join([WORD]*7)+rb'\])')

def verify(path,expected,batch):
    if not __debug__:raise RuntimeError("the geometry checker requires normal Python, without -O")
    aps={sum(1<<((a+d*j)%101) for j in range(4)) for a in range(101) for d in range(1,51)}
    assert len(aps)==5050
    counts={}
    with path.open("rb") as stream,mmap.mmap(stream.fileno(),0,access=mmap.ACCESS_READ) as data:
        offset=0
        while offset<len(data):
            record=ROOT.match(data,offset)
            if record is None:raise ValueError(f"bad root at offset {offset}")
            i=int(record[1]);offset=record.end()
            if i in counts or str(i) not in expected:raise ValueError(f"unexpected or repeated root {i}")
            want=expected[str(i)]
            core=sum(1<<x for x in want["eight"])
            solution=int(want["representative"],0)
            if solution.bit_count()!=31 or core&~solution or any(not a&~solution for a in aps):
                raise ValueError("invalid expected completion")
            outside=FIELD^solution
            if {a&outside for a in aps if (a&outside).bit_count()==1}!={1<<k for k in range(101) if outside>>k&1}:
                raise ValueError("the expected completion admits an extension")
            seen=ordinary=0
            columns=[bytearray() for _ in range(9)]
            def flush():
                n=len(columns[0])//16
                if n:
                    p,z,can,*planes=[int.from_bytes(buf,"little") for buf in columns]
                    while planes and not planes[-1]:planes.pop()
                    check_geometry(n,p,z,can,planes,30)
                    for buf in columns:buf.clear()
            def tree(p,z):
                nonlocal offset,seen,ordinary
                node=NODE.match(data,offset)
                if node is None:raise ValueError(f"bad node at byte {offset}")
                offset=node.end()
                if node[1] is not None:
                    x=int(node[1])
                    if x>=101 or (p|z)>>x&1:raise ValueError("invalid split")
                    tree(p|1<<x,z)
                    if data[offset:offset+1]!=b",":raise ValueError("missing right subtree")
                    offset+=1
                    tree(p,z|1<<x)
                    if data[offset:offset+1]!=b"]":raise ValueError("unclosed branch")
                    offset+=1
                elif node[2] is not None:
                    if int(node[2],16)!=p or p!=solution:raise ValueError("unexpected exception")
                    seen+=1
                else:
                    can,*planes=[int(node[j],16) for j in range(3,10)]
                    if p&~can or z&can or can&~FIELD or any(v&~can for v in planes):
                        raise ValueError("palette violates the declared path")
                    for buf,w in zip(columns,[p,z,can,*planes],strict=True):
                        buf.extend(w.to_bytes(16,"little"))
                    ordinary+=1
                    if len(columns[0])==batch*16:flush()
                    if ordinary%1000000==0:print(f"class {i}: {ordinary} ordinary leaves checked or in current batch",flush=True)
            tree(core,0)
            flush()
            if seen!=1 or data[offset:offset+2]!=b"]\n":raise ValueError("incomplete or repeated completion")
            offset+=2
            counts[i]=dict(ordinary=ordinary,exceptional=seen)
            print(f"Class {i}: {ordinary} exclusion leaves and one exact, saturated completion.",flush=True)
    if {str(k) for k in counts}!=set(expected):raise ValueError("root coverage is incomplete")
    return counts

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trees",type=Path)
    parser.add_argument("witnesses",type=Path)
    parser.add_argument("--batch",type=int,default=6000)
    parser.add_argument("--save",type=Path)
    args=parser.parse_args()
    if not 1<=args.batch<=30000:parser.error("invalid batch size")
    result=verify(args.trees,json.loads(args.witnesses.read_text()),args.batch)
    if args.save:args.save.write_text(json.dumps(result,indent=2)+"\n")
