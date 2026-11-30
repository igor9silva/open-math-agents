"""Compare the physical fringe formulas with exhaustive arithmetic-window tests."""
from itertools import combinations
from math import prod


def masks(p,d,n):
    return [sum(1<<(a+i*d) for i in range(p)) for a in range(n-(p-1)*d)]


def fringe(p,d,t,holes):
    w=p*d
    left={x for x in holes if x<t}
    middle={x%d for x in holes if t<=x<w}
    right={y for y in holes if w<=y<w+t}
    pairs={}
    for c in set(range(d))-middle:
        lo=max((x for x in left if x%d==c),default=-1)
        hi=min((y for y in right if y%d==c),default=w+t+1)
        if lo>=0 and hi<w+t and hi<=w+lo:
            pairs[c]=(lo,hi)
    return left,right,pairs,set(range(d))-middle-pairs.keys()


def all_small():
    cases=costs=0
    for n in range(1,13):
        for p in range(1,n+1):
            for d in range(1,n//p+1):
                w=p*d
                t=n-w
                if t>w: continue
                edges=masks(p,d,n)
                # Dynamic programming over every possible addition, independent
                # of the line classification or any proposed cost formula.
                full=(1<<n)-1
                table=[0]*(full+1)
                for word in range(full,-1,-1):
                    ok=all(word&e for e in edges)
                    if not ok:
                        table[word]=1+min(table[word|1<<x] for x in range(n) if not word>>x&1)
                    holes={x for x in range(n) if word>>x&1}
                    left,right,pairs,bad=fringe(p,d,t,holes)
                    assert ok==(not bad)
                    if t+d<=w:
                        assert table[word]==len(bad)
                        assert all((word|sum(1<<((p-1)*d+c) for c in bad))&e for e in edges)
                        costs+=1
                    if ok:
                        assert d+len(left)+len(right)<=len(holes)+len(pairs)
                        assert len(set(x for x,y in pairs.values()))==len(pairs)
                        assert len(set(y for x,y in pairs.values()))==len(pairs)
                    cases+=1
    print(f'{cases:,} physical-window cases; {costs:,} independently minimized additive costs.')


def offset_example():
    p,d,j=5,3,2
    b=p-d-1
    t=b*p+j
    n=p*d+t
    constraints=masks(p,d,n)+masks(p,1,n)
    sharp=None
    tested=0
    for size in range(p+j-1):
        for subset in combinations(range(n),size):
            mask=sum(1<<x for x in subset)
            if not all(mask&e for e in constraints): continue
            left,right,pairs,bad=fringe(p,d,t,subset)
            assert not bad and max(len(left),len(right))-len(pairs)<=j-1
            # Choose the worst prefix separately in every residue line.
            excess=0
            cuts=[]
            for c in range(d):
                l=[x for x in left if x%d==c]
                r=[y-p*d for y in right if y%d==c]
                vals=[sum(x<cut for x in l)-sum(y<cut for y in r) for cut in range(t+1)]
                excess+=max(vals)
                cuts.append(vals.index(max(vals)))
            assert excess<=j-1
            if excess==j-1 and sharp is None: sharp=subset,cuts
            tested+=1
    assert sharp
    print(f'{tested:,} affordable two-step examples at p=5,d=3,j=2. '
          f'Sharp prefix defect {j-1} at holes {sharp[0]}, cutoffs {sharp[1]}.')


def grid_examples():
    prime=lambda n: n>=2 and all(n%k for k in range(2,int(n**.5)+1))
    values=[]
    primes=[p for p in range(2,300) if prime(p)]
    for b,p in zip(primes,primes[1:]):
        g=p-b
        remainder=g*g+2
        if remainder>=b: continue
        n=p*(p-1)+g+2
        t=n-p*b
        holes=set(range(b-1,n,b))
        left,right,pairs,bad=fringe(p,b,t,holes)
        assert bad==set(range(b-1))
        central=[sum(1 for x in range(c,p*b,b) if x>=t) for c in range(b-1)]
        assert prod(central)==b**remainder*(b+1)**(b-1-remainder)
        # The residues of each other step cover the entire grid period.
        for d in range(1,(n-1)//(p-1)+1):
            if d!=b:
                assert len({i*d%b for i in range(p)})==b
        values.append((p,b))
        if p==13:
            assert prod(central)==36735088896 and len(holes)==14 and len(bad)==10
    print(f'{len(values)} consecutive-prime grids below 300; all minimum-repair counts agree.')


if __name__=='__main__':
    all_small()
    offset_example()
    grid_examples()
