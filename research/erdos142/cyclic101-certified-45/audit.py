"""Check local values and the integer affine average of a signed polynomial.

Every high-degree term is transported to an explicit normalized support.
Matching supports therefore have the same global incidence, even when a
certificate only uses a subset of all possible configurations.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json


def normalize(s, p):
    base,second=s[:2]
    # Normalize any ordered pair of marked points to 0 and 1. Keep and verify
    # a witness in addition to constructing the label used for cancellation.
    best=None
    for a,b in permutations(s,2):
        u=pow((b-a)%p,-1,p)
        v=-u*a%p
        mapped=tuple(sorted((u*x+v)%p for x in s))
        if best is None or mapped<best[0]:
            best=(mapped,u,v)
    shape,u,v=best
    assert u%p and set(shape)=={(u*x+v)%p for x in s}
    return shape


def audit(path):
    data=json.loads(path.read_text())
    n,p,m=data["n"],data["period"],data["target"]
    assert p==101 and 0<m<=p and 0<n<=24
    sites=data.get("positions",list(range(n)))
    assert len(sites)==len(set(sites))==n and all(0<=x<p for x in sites)
    coord={x:i for i,x in enumerate(sites)}
    profile=[0]*(1<<n)
    profile[0]=data["constant"]
    sums=Counter()
    seen=set()
    for weight,ix in data["coefficients"]:
        assert isinstance(weight,int) and weight and ix==sorted(set(ix))
        assert ix and all(0<=i<n for i in ix)
        mask=sum(1<<i for i in ix)
        assert mask not in seen
        seen.add(mask)
        profile[mask]=weight
        terms=tuple(sites[i] for i in ix)
        shape=normalize(terms,p) if len(terms)>=3 else tuple(range(len(terms)))
        sums[shape]+=weight
    for i in range(n):
        step=1<<i
        for base in range(0,1<<n,2*step):
            for j in range(base,base+step):
                profile[j+step]+=profile[j]
    edges=set()
    for a in sites:
        for d in range(1,p):
            q=[(a+i*d)%p for i in range(4)]
            if all(x in coord for x in q):
                edges.add(sum(1<<coord[x] for x in q))
    feasible=[f for w,f in enumerate(profile) if not any(w&e==e for e in edges)]
    total=p*(p-1)*data["constant"]+(p-1)*m*sums[(0,)]+m*(m-1)*sums[(0,1)]
    ratios=Counter(normalize((0,1,i),p) for i in range(2,p))
    multipliers={Fraction(sums[shape],mult) for shape,mult in ratios.items()}
    assert len(multipliers)==1
    factor=multipliers.pop()
    total+=factor*m*(m-1)*(m-2)
    assert all(c==0 for shape,c in sums.items() if len(shape)>=4)
    assert min(feasible)>=0 and total==data["expected_times_10100"] and total<0
    print(path.name,"local APs",len(edges),"patterns",len(feasible),"minimum",min(feasible),
          "minimizers",feasible.count(min(feasible)),"triple multiplier",factor,
          "scaled exact sum",total,flush=True)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("certificates",type=Path,nargs="+")
    for path in p.parse_args().certificates:
        audit(path)
