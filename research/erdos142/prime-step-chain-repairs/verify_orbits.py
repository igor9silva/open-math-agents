"""Audit prescribed physical columns and exact one-step costs on finite integer intervals."""
from itertools import combinations
from math import gcd
from random import Random
from verify_counts import minimum


def allowed_starts(N, p, d, restored):
    return {x - i*d for x in restored for i in range(p)
            if 1 <= x-i*d and x-i*d+(p-1)*d <= N}


def check_holes(N, p, d, X, H):
    assert all(1 <= y <= N for y in H) and X.isdisjoint(H)
    assert all(any(s+i*d in H for i in range(p)) for s in allowed_starts(N,p,d,X))


def independent_cost(N, p, d, X):
    total, count = 0, 1
    for a in range(1, min(d,N)+1):
        length = 1 + (N-a)//d
        centers = {(x-a)//d for x in X if x>=a and (x-a)%d == 0}
        cost, ways = minimum(length,centers,p)
        total += cost
        count *= ways
    return total, count


def construct(N,p,d,c,X,V):
    edges = sorted(X | {x+p*d for x in X})
    offsets = sorted(h for h in range(1,p) if (c-h*d)%p in V)
    assert len(offsets) == len(edges)
    H = {b-h*d for b,h in zip(edges,offsets) if 1 <= b-h*d <= N}
    check_holes(N,p,d,X,H)
    colors = {y%p for y in H}
    assert len(colors) == len(H) and colors <= V
    return H


def main():
    rng=Random(142)
    cases=interior=assignments=multi=0
    for p in range(2,14):
        for d in range(1,10):
            if gcd(p,d)!=1:
                continue
            for _ in range(64):
                c=rng.randrange(p)
                N=rng.randint(1,7*p*d)
                possible=[x for x in range(1,N+1) if x%p==c]
                X=set(rng.sample(possible,k=rng.randrange(min(6,len(possible))+1)))
                total=len(X)+sum(x+p*d not in X for x in X)
                cost,count=independent_cost(N,p,d,X)
                assert cost <= total
                cases+=1
                room=all((p-1)*d<x and x+(p-1)*d<=N for x in X)
                if room:
                    assert total==cost
                    interior+=1
                palette=sorted(set(range(p))-{c})
                if total<=len(palette):
                    for V in [set(palette[:total]),set(rng.sample(palette,total))]:
                        H=construct(N,p,d,c,X,V)
                        if room:
                            assert len(H) == cost and {y%p for y in H} == V
                        assignments+=1
                Ds={k for k in range(1,6) if gcd(k,p)==1 and rng.randrange(2)}
                sizes={k:len(X)+sum(x+p*k not in X for x in X) for k in Ds}
                budget=sum(sizes.values())
                links={(x,y) for x,y in combinations(sorted(X),2) if (y-x)//p in Ds}
                assert budget+len(links)==2*len(Ds)*len(X)
                if budget<=len(palette):
                    V=rng.sample(palette,budget)
                    H=set()
                    start=0
                    for k,q in sorted(sizes.items()):
                        H |= construct(N,p,k,c,X,set(V[start:start+q]))
                        start+=q
                    for k in Ds:
                        check_holes(N,p,k,X,H)
                    assert len({y%p for y in H})==len(H) and len(H)<=budget
                    multi+=1
    X={32,39,53,74};p=7;d=3;N=100
    H=construct(N,p,d,4,X,set(range(p))-{4})
    assert H=={29,33,44,48,59,77} and independent_cost(N,p,d,X)==(6,2646)
    print('Physical one-step profiles:',cases,'with full interior room:',interior)
    print('Prescribed one-step allocations:',assignments,'simultaneous allocations:',multi)
    print('p=7, step=3, centers',sorted(X),'one optimal repair',sorted(H),'minimum 6, count 2646')


if __name__=='__main__':
    main()
