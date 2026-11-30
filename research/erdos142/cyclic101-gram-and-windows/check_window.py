"""Independently verify integer Gram and local-window certificates modulo 101."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json

from check_exact import P, shape


def selected(mask,n):
    return tuple(x for x in range(n) if mask>>x&1)


def direct_window(width,terms):
    edges=[sum(1<<(a+i*d) for i in range(4))
           for d in range(1,(width-1)//3+1) for a in range(width-3*d)]
    top=None
    count=0
    for word in range(1<<width):
        if any(word & e == e for e in edges):
            continue
        value=sum(w for t,w in terms if word&t==t)
        top=value if top is None else max(value,top)
        count+=1
    return top,count


def flag_rows(quadruples,indices):
    out=set()
    for s in quadruples:
        for assigned in range(16):
            ones=tuple(x for i,x in enumerate(s) if assigned>>i&1)
            zeros=tuple(x for x in s if x not in ones)
            coefficients=Counter()
            for degree in range(len(zeros)+1):
                for t in combinations(zeros,degree):
                    coefficients[indices[shape((*ones,*t))]]+=(-1)**degree
            out.add(tuple(sorted((i,w) for i,w in coefficients.items() if w)))
    return sorted(out)


def verify(data):
    m,n=data["excluded_size"],data["window"]
    assert data["prime"]==101 and type(m) is int and 4<=m<=P and type(n) is int and 1<=n<=P
    u,L,e=data["kernel"],data["gram_factor"],data["equalities"]
    assert len(u)==P and len(L)==50 and all(len(row)==50 for row in L)
    assert all(type(x) is int for row in [u,e,*L] for x in row)
    corr=[sum(u[i]*u[(i+d)%P] for i in range(P)) for d in range(P)]
    coeff=Counter()
    for r,row in enumerate(L,1):
        for s,column in enumerate(L,1):
            product=sum(x*y for x,y in zip(row,column))
            for d,c in enumerate(corr):
                coeff[shape((r,-r,d+s,d-s))]+=product*c
    bases=[(),(0,),(0,1),*sorted({shape((0,1,t)) for t in range(2,P)})]
    assert len(e)==len(bases)+2
    coeff[()]-=e[0]
    coeff[shape((0,1,2,3))]-=e[1]
    for s,w in zip(bases,e[2:]):
        coeff[s]+=w*(m-len(s))
        for x in range(P):
            if x not in s:
                coeff[shape((*s,x))]-=w
    terms=data["window_terms"]
    assert all(type(mask) is int and 0<=mask<1<<n and mask.bit_count()<=4 and type(w) is int for mask,w in terms)
    for mask,w in terms:
        coeff[shape(selected(mask,n))]-=w
    if data["flag_multipliers"]:
        reps=sorted(coeff,key=lambda s:(len(s),s))
        indices={s:i for i,s in enumerate(reps)}
        flags=flag_rows([s for s in reps if len(s)==4],indices)
        for j,v in data["flag_multipliers"]:
            assert type(j) is int and 0<=j<len(flags) and type(v) is int and v>=0
            for i,w in flags[j]:
                coeff[reps[i]]+=w*v
    top,local_count=direct_window(n,terms)
    upper=sum(max(0,w) for w in coeff.values())
    margin=-e[0]-top-upper
    assert (top,upper,margin)==(data["window_max"],data["positive_residual"],data["strict_margin"])
    assert len(coeff)==437 and margin>0
    print(f"Excludes cardinality {m}; global upper bound {m-1}.")
    print(f"Checked {len(coeff)} affine shapes and {local_count} admissible words of length {n}.")
    print(f"Local maximum {top}; positive residual sum {upper}; strict gap {margin}.")
    return coeff

if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("certificate",type=Path)
    verify(json.loads(args.parse_args().certificate.read_text()))
