"""Check the finite macro certificate, all six-site triple systems, and rigorous coefficient bounds."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

def old_macro_weights():
    # Data from 555tery, research log 13, clipped to 3/4 as in log 22.
    bands=[
        (1,2,{1:24,3:24,5:24,7:24,8:24}),
        (2,3,{1:24,2:10,3:12,4:2,5:26,7:36,8:24}),
        (3,4,{1:24,3:24,5:24,7:24,8:48}),
        (4,5,{1:13,2:12,3:24,5:25,7:47,8:23}),
        (5,6,{1:24,3:12,5:36,7:36,8:36}),
        (6,7,{1:24,3:12,4:20,5:36,7:36,8:16}),
        (7,8,{1:20,2:4,3:20,4:16,5:52,6:12,7:20}),
        (8,11,{1:28,2:16,3:20,4:28,5:44}),
        (11,12,{1:23,2:13,3:36,4:36,5:36}),
        (12,15,{1:24,2:24,3:48,4:24}),
        (15,20,{1:36,2:36,3:36}),(20,21,{1:72}),
        (21,30,{2:72}),(30,60,{1:72})]
    rows={}
    for start,end,weights in bands:
        for i in range(start,end):
            row=dict(weights)
            over=max(0,sum(row.values())-108)
            for k in sorted(row):
                drop=min(over,row[k])
                row[k]-=drop;over-=drop
            assert over==0 and sum(row.values())<=108
            assert all(0<=w and k*(i+1)<=60 for k,w in row.items())
            rows[i]=row
    assert set(rows)==set(range(1,60))
    cases=0
    for i,left in rows.items():
        for j in range(i,60):
            right=rows[j]
            for t in range(1,3600//(i*j)+1):
                first=sum(w for k,w in left.items() if t%k==0 and t*j<=60*k)
                second=sum(w for k,w in right.items() if t%k==0 and t*i<=60*k)
                assert first+second<=144
                cases+=1
    score=Q(sum(sum(row.values()) for row in rows.values()),60*144)
    assert cases==41286 and score==Q(137,240)
    return score,cases

def small_systems():
    triples=[sum(1<<x for x in e) for e in combinations(range(6),3)]
    groups=[[] for _ in triples]
    for combo in combinations(range(20),3):
        a,b,c=(triples[i] for i in combo)
        if any(diff&~last==0 for diff,last in ((a^b,c),(b^c,a),(a^c,b))):
            groups[combo[-1]].append(sum(1<<i for i in combo))
    sizes=Counter()
    def extend(i,mask):
        if i==20:
            sizes[mask.bit_count()]+=1;return
        extend(i+1,mask)
        add=mask | 1<<i
        if all(add&e!=e for e in groups[i]):extend(i+1,add)
    extend(0,0)
    assert sum(map(len,groups))==240 and max(sizes)==8 and sizes[8]==15
    return sizes

def log_range(a,b,m):
    # log(a/b) = 2 sum z^(2i+1)/(2i+1), z=(a-b)/(a+b).
    z=Q(a-b,a+b)
    assert 0<=z<1
    val=2*sum(z**(2*i+1)/(2*i+1) for i in range(m))
    return val,val+2*z**(2*m+1)/((2*m+1)*(1-z*z))

def b_interval(macro,limit=100000):
    scale=10**25
    lo,hi=log_range(3,1,48)
    lower,upper=macro+lo/4,macro+hi/4
    lower_units=upper_units=0
    for k in range(5,limit+1):
        lo,hi=log_range(k-1,k-2,12 if k<40 else 4)
        lower_units+=(lo*scale)//k
        upper_units-=( -hi*scale)//k
    return (lower+Q(lower_units,scale)+Q(1,limit),
            upper+Q(upper_units,scale)+(Q(1,limit-1)+Q(1,limit))/2)

def j_interval(m=22,n=44):
    z=Q(1,3)
    joint=sum(z**(2*i+j+2)/(4*(2*i+1)*(2*i+j+2)) for i in range(m) for j in range(n))
    tail=z*z*(z**(2*m)+z**n)/(4*(1-z*z)*(1-z))
    return joint,joint+tail

def extra_interval(cutoff,terms=24):
    # Integral on cutoff < u < 1/4, with z=u/(1-u).
    left=cutoff/(1-cutoff)
    right=Q(1,3)
    assert 0<left<right
    partial=sum((right**(2*i+1)-left**(2*i+1))/(4*(2*i+1)**2)
                for i in range(terms))
    tail=right**(2*terms+1)/(4*(2*terms+1)**2*(1-right**2))
    return partial,partial+tail

def packing_capacity(n):
    edges=[frozenset(v) for v in combinations(range(n),3)]
    def pair(a,b):
        return len(a&b)>={5:0,7:1,8:2}[n]
    def triple(a,b,c):
        if n==8:
            return True
        if a|b==a|c or b|a==b|c or c|a==c|b:
            return False
        return n==5 or not (len(a&b)==1 and a&b==a&c==b&c)
    best=0
    def extend(selected,pool):
        nonlocal best
        best=max(best,len(selected))
        for i,x in enumerate(pool):
            if len(selected)+len(pool)-i<=best:
                break
            rest=[y for y in pool[i+1:]
                  if pair(x,y) and all(triple(x,y,z) for z in selected)]
            extend(selected+[x],rest)
    extend([],edges)
    return best

def enclosure(lo,hi,places=13):
    unit=10**places
    def display(n):return f'{n//unit}.{n%unit:0{places}d}'
    return f'[{display(lo*unit//1)}, {display(-((-hi*unit)//1))}]'

if __name__=='__main__':
    macro,cases=old_macro_weights()
    print('Clipped macro weight:',macro,'pair inequalities:',cases,flush=True)
    print('Cancellative families by size:',dict(sorted(small_systems().items())),flush=True)
    a,b=b_interval(macro);x,y=j_interval()
    assert a>Q(11148535266,10**10)
    assert x>Q(9,512) and a+x>Q(113325611,10**8)
    print('B*',enclosure(a,b),'J',enclosure(x,y),'B*+J',enclosure(a+x,b+y),flush=True)
    capacities={n:packing_capacity(n) for n in (5,7,8)}
    assert capacities=={5:4,7:8,8:6}
    e,f=extra_interval(Q(1,6))
    assert a+x+e>Q(116743641,10**8)
    print('Capacities on five, seven and eight sites:',capacities,flush=True)
    print('One-sixth triple integral',enclosure(x+e,y+f),
          'B* plus this integral',enclosure(a+x+e,b+y+f),flush=True)
