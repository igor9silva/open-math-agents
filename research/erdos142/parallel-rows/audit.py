"""Independently search for long progressions and count finite common obstructions."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd,lcm

def subsets(items):
    for n in range(1,len(items)+1):
        yield from combinations(items,n)

def direct(k,s,d,u=None,v=None):
    if u is None:u=k-1
    if v is None:v=k-1
    occupied=sum(1<<(j*s) for j in range(u)) | sum(1<<(d+j*s) for j in range(v))
    for t in range(1,max(0,occupied.bit_length()-1)//(k-1)+1):
        starts=occupied
        for j in range(1,k):
            starts &= occupied>>(j*t)
            if not starts:break
        if starts:return True
    return False

def forbidden(k,s,d):
    m=k//2
    return ((d%s==0 and 1<=d//s<=2*m) or
            ((2*d)%s==0 and (2*d//s)%2==1 and 2*d//s<2*m))

def unequal(k,u,v,s,d):
    if max(u,v)>=k:return True
    if d%s==0:
        h=d//s
        return (h<=u and k<=h+v) or (k%2==0 and u==v==k-1 and h==k)
    r,rem=divmod(2*d,s)
    return rem==0 and r%2==1 and r+k<=2*u+1 and k<=2*v+1

def check_unequal():
    checks=0
    for k in range(3,14):
        for u in range(k):
            for v in range(k):
                for s in range(1,7):
                    for d in range(1,(k+1)*s+1):
                        assert direct(k,s,d,u,v)==unequal(k,u,v,s,d),(k,u,v,s,d)
                        checks+=1
    print(checks,'unequal-row threshold tests at lengths 3 to 13.',flush=True)

def marks(m):
    return set(range(1,2*m+1))|{2*j for j in range(1,2*m+1)}

def shapes(m):
    t=marks(m)
    period=lcm(*t)
    table=sorted(period//v for v in t)
    normalized={tuple(i//gcd(*p) for i in p) for p in subsets(table)}
    assert tuple(table) in normalized and max(table)==period
    return period,Counter(p[-1] for p in normalized)

def direct_counts(m,cap):
    fibers=defaultdict(list)
    for s in range(1,cap+1):
        for v in marks(m):fibers[s*v].append(s)
    failures={p for value in fibers.values() for p in subsets(sorted(value))}
    return Counter(p[-1] for p in failures)

def main():
    checks=0
    for k in range(3,25):
        for s in range(1,13):
            for d in range(1,(k+2)*s+2):
                assert direct(k,s,d)==forbidden(k,s,d),(k,s,d)
                checks+=1
    print(checks,'direct placement tests at lengths 3 to 24.')
    check_unequal()
    print('m, lengths, least period, primitive shapes, failures at the period')
    for m in range(1,7):
        p,c=shapes(m)
        f=lambda n:sum(v*(n//q) for q,v in c.items())
        print(m,(max(3,2*m),2*m+1),p,sum(c.values()),f(p),flush=True)
        if m<=4:
            limit=min(2*p,240)
            raw=direct_counts(m,limit)
            assert all(f(i)-f(i-1)==raw[i] for i in range(1,limit+1))
        assert f(3*p+17)==3*f(p)+f(17)

if __name__=='__main__':main()
