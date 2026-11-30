"""Encode one normalized quartic occupancy slice as a SAT problem."""
import argparse
import json
from pathlib import Path


def encode(word, blocked):
    prime = 101
    first = [pow(16, i, prime) for i in range(25)]
    groups = [[scale*x % prime for x in first] for scale in (1,2,4,8)]
    fixed = {0: False}
    if word is not None:
        if not 0 <= word < 2**25 or word.bit_count()!=9:
            raise ValueError("expected a nine-element first class")
        fixed.update({x:bool((word>>i)&1) for i,x in enumerate(first)})
    edges = {tuple(sorted((a+d*j)%prime for j in range(4))) for a in range(prime) for d in range(1,51)}
    if len(edges)!=5050:
        raise ValueError("incorrect progression list")
    excluded = {v for v,mark in fixed.items() if not mark}
    marked = {v for v,mark in fixed.items() if mark}
    for edge in edges:
        missing=set(edge)-marked
        if len(missing)==1: excluded.update(missing)
    if marked & excluded:
        raise ValueError("inconsistent first class")
    clauses=[]
    for edge in sorted(edges):
        if excluded.isdisjoint(edge): clauses.append([-(x+1) for x in edge if x not in marked])
    for points in blocked:
        if not (marked<=set(points) and excluded.isdisjoint(points)):continue
        clauses.append([-(x+1) for x in points if x not in marked])
    next_var=prime

    def unary(literals,limit):
        nonlocal next_var
        if len(literals)<=1:return literals
        mid=len(literals)//2
        left=unary(literals[:mid],limit)
        right=unary(literals[mid:],limit)
        merged=list(range(next_var+1,next_var+1+min(limit,len(left)+len(right))))
        next_var+=len(merged)
        for i in range(len(left)+1):
            for j in range(len(right)+1):
                if 0<i+j<=len(merged):
                    clauses.append(([-left[i-1]] if i else [])+([-right[j-1]] if j else [])+[merged[i+j-1]])
                if i+j<len(merged):
                    clauses.append(([left[i]] if i<len(left) else [])+([right[j]] if j<len(right) else [])+[-merged[i+j]])
        return merged

    for group,quota in zip(groups,(9,9,9,4)):
        need=quota-len(marked.intersection(group))
        remaining=[x+1 for x in group if x not in excluded and x not in marked]
        if need<0 or len(remaining)<need: clauses.append([]);continue
        tree=unary(remaining,need+1)
        if need: clauses.append([tree[need-1]])
        if need<len(tree): clauses.append([-tree[need]])
    for x in sorted(marked):clauses.append([x+1])
    for x in sorted(excluded):clauses.append([-(x+1)])
    return next_var,clauses


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--word",type=int)
    parser.add_argument("--block-known",type=Path)
    args=parser.parse_args()
    blocked=[] if args.block_known is None else [r["points"] for r in json.loads(args.block_known.read_text())["placements"]]
    n,clauses=encode(args.word,blocked)
    args.output.write_text(f"p cnf {n} {len(clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses))
    print(n,"variables,",len(clauses),"clauses")
