"""Fit extra sites while keeping two points above every residue of a sixth-power coset."""
import argparse
from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import random
from ortools.sat.python import cp_model

P = 3259
M = 3*P
HERE = Path(__file__).resolve().parent


@lru_cache(None)
def support(coset):
    return frozenset(pow(3,coset,P)*pow(x,6,P)%P for x in range(P))


@lru_cache(None)
def difficulty(coset,x):
    D=support(coset)
    ends,interior=set(),set()
    for y in D:
        d=(y-x)%P
        z=(x+2*d)%P
        if z not in D:
            continue
        w,b=(x+3*d)%P,(x-d)%P
        if w in D:
            ends.add(w)
        if b in D:
            interior.add((b,y,z))
    return ends,interior


def options(coset,start,width):
    D=support(coset)
    forced={r:v%3 for r in D for v in (r,r+P,r+2*P) if (v-start)%M>=width}
    choices=[]
    for x in range(P):
        if x in D:
            continue
        ends,interior=difficulty(coset,x)
        for t in (x,x+P,x+2*P):
            c=t%3
            if (t-start)%M>=width or any(r in forced and forced[r]!=c for r in ends):
                continue
            def hole(r):
                return c if r in ends else forced.get(r,-1)
            cost=0
            for a,b,d in interior:
                chips=[hole(a),hole(b),hole(d)]
                if chips[1]>=0:
                    chips[1]=(2*c-chips[1])%3
                filled=[v for v in chips if v>=0]
                if len(filled)!=len(set(filled)):
                    break
                cost+=3-len(filled)
            else:
                choices.append((t,len(ends)+2*len(interior)+cost/5))
    return choices


def edges_through(outside,possible):
    edges=set()
    for x in outside:
        for d in range(1,M):
            y,z=(x+d)%M,(x+2*d)%M
            if y not in possible or z not in possible:
                continue
            for w in ((x+3*d)%M,(x-d)%M):
                if w in possible:
                    edges.add(tuple(sorted({x,y,z,w})))
    return sorted(edges)


def normalize(absolute):
    ordered=sorted(absolute)
    # Any cyclically shortest containing interval follows one of the largest gaps.
    _,start=max(((v-ordered[i-1])%M,-v) for i,v in enumerate(ordered))
    start=-start
    pts=sorted((v-start)%M for v in ordered)
    return start,pts


def verify(points):
    S=set(points)
    if not len(S)==len(points) or not all(0<=v<M for v in S):
        raise ValueError("invalid point list")
    for x in points:
        for y in points:
            if x!=y and (2*y-x)%M in S and (3*y-2*x)%M in S:
                raise ValueError(f"four-term progression from {x} to {y}")


def solve(coset,start,width,outside,seconds,seed,required=(),incumbent=None):
    D=support(coset)
    model=cp_model.CpModel()
    holes={}
    base=set()
    for r in sorted(D):
        variables=[model.new_bool_var(f"h{r}_{c}") for c in range(3)]
        model.add_exactly_one(variables)
        for v in (r,r+P,r+2*P):
            holes[v]=variables[v%3]
            if (v-start)%M<width: base.add(v)
            else: model.add(holes[v]==1)
    take={v:model.new_bool_var(f"e{v}") for v in outside}
    for v in required:
        model.add(take[v] == 1)
    for edge in edges_through(set(outside),base|set(outside)):
        model.add_bool_or([holes[t] if t in base else take[t].Not() for t in edge])
    if incumbent is not None:
        for v, hole in holes.items():
            model.add_hint(hole, int(v not in incumbent))
        for v, present in take.items():
            model.add_hint(present, int(v in incumbent))
        model.add(sum(take.values()) >= len(incumbent) - 2*len(D))
    model.maximize(sum(take.values()))
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=seed
    status=solver.solve(model)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return None
    extra={v for v in outside if solver.value(take[v])}
    points={v for v in base if not solver.value(holes[v])}|extra
    if len(points)!=1088+len(extra) or not all((v-start)%M<width for v in points):
        raise ValueError("incorrect reconstructed occupancy")
    shift,pts=normalize(points)
    return dict(modulus=M,size=len(pts),width=1+pts[-1],coset=coset,start=shift,points=pts,
                extra=sorted(extra),pool_size=len(outside),restricted_upper=solver.best_objective_bound,
                solver_status=solver.status_name(status))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width",type=int)
    cli.add_argument("--placements",type=Path)
    cli.add_argument("--start",type=int,default=0)
    cli.add_argument("--coset",type=int,default=0)
    cli.add_argument("--pool",type=int,default=68)
    cli.add_argument("--rounds",type=int,default=6)
    cli.add_argument("--seconds",type=float,default=3)
    cli.add_argument("--seed",type=int,default=101)
    args=cli.parse_args()
    if not 2*P<=args.width<=M:
        cli.error("the window must fit at least two complete periods")
    rng=random.Random(args.seed)
    if args.placements:
        groups=defaultdict(set)
        for row in args.placements.read_text().splitlines():
            coset,_,v,s,w=map(int,row.split())
            if w!=args.width: raise ValueError("inconsistent window")
            groups[coset,s%P].add((v+s%P-s)%M)
        starts=sorted(groups,key=lambda k:(-len(groups[k]),k))
    else:
        starts=[(args.coset,args.start)]
        groups=None
    if not starts:
        print("no viable individual placements",flush=True)
        return
    best=(0,0)
    initial=None
    for it in range(args.rounds):
        key=starts[it%len(starts)]
        if initial is None or len(starts)>1:
            initial=options(*key,args.width) if groups is None else [
                (v,sum(len(l) for l in difficulty(key[0],v%P))) for v in sorted(groups[key])]
        candidates=[x for x,cost in sorted(initial,key=lambda pair:pair[1]+rng.random()*(4+2*it))]
        if not candidates: continue
        row=solve(*key,args.width,candidates[:args.pool],args.seconds,rng.randint(0,2**30))
        if row is None: continue
        print(it,*key,len(candidates),row["pool_size"],row["size"],row["width"],row["solver_status"],flush=True)
        rank=row["size"],-row["width"]
        if rank>best:
            verify(row["points"])
            out=HERE/f"witness-{args.width}-{args.seed}.json"
            tmp=out.with_suffix(".tmp")
            tmp.write_text(json.dumps(row,separators=(",",":"))+"\n")
            tmp.replace(out)
            best=rank


if __name__=="__main__":
    main()
