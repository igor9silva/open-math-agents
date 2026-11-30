"""Audit the physical incidence inequalities directly on sites and AP windows."""
from itertools import combinations, product
from math import isqrt

def prime(d):
    return d >= 2 and all(d % k for k in range(2, isqrt(d)+1))

def windows(p, n, d):
    return [sum(1 << (a+i*d) for i in range(p)) for a in range(n-(p-1)*d)]

def support(p, d, x, y):
    return 0 < y-x <= p*d and (y-x) % d == 0

def grid_case(p, j, spacing, residue):
    n = p*(p-1)+j
    return tuple(range(residue, n, spacing))

def audit(p, j, S, h, directions):
    n, t, w = p*(p-1)+j, (S-1)*p+j, p*(p-S)
    assert 0 < j <= S < p and t <= w and len(h) <= p+j-2
    left = [x for x in h if x < t]
    right = [y for y in h if y >= w]
    assert max(len(left),len(right)) <= S+j-2
    layers = {}
    for d in directions:
        pairs = {(x,y) for x,y in product(left,right) if support(p,d,x,y)}
        layers[d] = pairs
        u = n-p*d
        central = [x for x in h if u <= x < p*d]
        center = {x%d for x in central}
        colors = {x%d for x,y in pairs}
        assert set(range(d))-center <= colors
        assert p-d+len(central)-len(center) <= j+len(colors)
        assert max(0,p-d-j) <= len(pairs)
    chosen = [d for d in directions if prime(d) and p < 2*d]
    used = set().union(*(layers[d] for d in chosen))
    missing = sum(d-len({x%d for x in h if n-p*d<=x<p*d}) for d in chosen)
    assert missing <= 2*len(used)
    for x,y in used:
        supporting = [d for d in chosen if (x,y) in layers[d]]
        assert len(supporting)<=2
        if len(supporting)==2:
            assert y-x==supporting[0]*supporting[1]
    if 2*S*S<p:
        all_pairs=set().union(*layers.values())
        for x,y in all_pairs:
            ds=[d for d in directions if (x,y) in layers[d]]
            assert len(ds)<=2 and (len(ds)<2 or y-x==ds[0]*ds[1])
    return len(left)*len(right),sum(len(v) for d,v in layers.items() if d<p-j),len(used)

def ambient(p,j,S):
    w, t = p*(p-S), (S-1)*p+j
    # Each fixed difference delta occurs max(0,t-|delta-w|) times.
    result = sum(max(0,t-abs(k*d-w)) for d in range(p-S,p-j) for k in range(1,p+1))
    assert result <= (S-j)*t*(t//(p-S)+1)
    if t<=44:
        independent = sum(support(p,d,x,y) for d in range(p-S,p-j)
                          for x in range(t) for y in range(w,w+t))
        assert result==independent
    return result

def factor_controls():
    tested=0
    for p in range(5,251):
        for s in range(1,isqrt((p-1)//2)+1):
            found={}
            for d in range(p-s,p+1):
                for q in range(p-2*s,p+1):
                    diff=d*q
                    if diff>=p*(p-2*s):
                        found.setdefault(diff,set()).add(d)
            assert all(len(ds)<=2 for ds in found.values())
            assert all(len(ds)<2 or diff==min(ds)*max(ds) for diff,ds in found.items())
            tested+=len(found)
    # Physical endpoints witnessing overlap two, both directions composite.
    p,j,s=101,2,6
    x,y=475,9595
    assert x<(s-1)*p+j and y>=p*(p-s) and 2*s*s<p
    assert [d for d in range(p-s,p-j) if support(p,d,x,y)]==[95,96]
    print(f'{tested:,} short-band differences checked; composite steps 95 and 96 share one pair.')

def main():
    factor_controls()
    sets=tests=positive=0
    for p in range(3,6):
        for S in range(1,p):
            for j in range(1,S+1):
                n = p*(p-1)+j
                if (S-1)*p+j>p*(p-S):
                    continue
                tests+=1
                ambient(p,j,S)
                all_windows={d:windows(p,n,d) for d in {1,*range(p-S,p)}}
                for k in range((n+p-1)//p,p+j-1):
                    for h in combinations(range(n),k):
                        bits=sum(1<<x for x in h)
                        if not all(bits&e for e in all_windows[1]):
                            continue
                        ds=[d for d in range(p-S,p) if all(bits&e for e in all_windows[d])]
                        _,weighted,_=audit(p,j,S,h,ds)
                        sets+=1
                        positive+=weighted>0
    print(f'{sets:,} affordable unit-window configurations and {tests} ambient rectangles checked.')
    grids=0
    for p in (7,11,13,17,23,29):
        for j in (2,3,4):
            for S in sorted({j,min(j+3,(p-1)//2),(p-1)//2}):
                if S<j or (S-1)*p+j>p*(p-S): continue
                n=p*(p-1)+j
                all_windows={d:windows(p,n,d) for d in range(p-S,p)}
                ambient(p,j,S)
                for spacing in range(p-3,p+1):
                    for residue in {0, spacing//2, spacing-1}:
                        h=grid_case(p,j,spacing,residue)
                        if len(h)>p+j-2: continue
                        bits=sum(1<<x for x in h)
                        assert all(bits&e for e in windows(p,n,1))
                        ds=[d for d in range(p-S,p) if all(bits&e for e in all_windows[d])]
                        _,weighted,_=audit(p,j,S,h,ds)
                        grids+=1
                        positive+=weighted>0
    print(f'{grids:,} additional grid configurations. {positive:,} cases had positive incidence in the offset band.')
    # The original one-exception grid has one central residue at d=11
    # and just one possible endpoint residue; the exact inclusion fails.
    p,j,S,d=13,4,5,11
    n=p*(p-1)+j
    h=grid_case(p,j,d,d-1)
    t,w=(S-1)*p+j,p*(p-S)
    central={x%d for x in h if n-p*d<=x<p*d}
    paired={x%d for x in h for y in h if x<t and y>=w and support(p,d,x,y)}
    assert central==paired=={10} and set(range(d))-central-paired==set(range(10))
    # A longer prime-column grid meets all the tested steps. For d<p
    # the first p residues of i*d modulo p are distinct.
    p,j,S=1009,2,20
    assert prime(p)
    h=grid_case(p,j,p,0)
    for d in range(p-S,p):
        assert len({i*d%p for i in range(p)})==p
    count,mass,prime_pairs=audit(p,j,S,h,range(p-S,p))
    t=(S-1)*p+j
    full=ambient(p,j,S)
    print(f'p={p}, j={j}, S={S}: selected {mass}/{count}; ambient {full}/{t*t}; '
          f'{prime_pairs} distinct prime-supported pairs. Ten missing classes at p=13,b=11.')

if __name__=='__main__':
    main()
