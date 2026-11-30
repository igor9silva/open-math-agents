"""Cross-check the exchange search against small exact spheres and two published seeds."""
from itertools import combinations
from pathlib import Path
import argparse
import random
import subprocess
import time

here=Path(__file__).resolve().parent
seeds={(5,119):1286348455206290918068438501522635742,
       (6,149):1404227383535053699527719348398816073529290620}

def edges(k,n):
    return [frozenset(range(a,a+k*d,d)) for d in range(1,(n-1)//(k-1)+1)
            for a in range(1,n-(k-1)*d+1)]

def run(k,n,t,base,timeout):
    start=time.monotonic()
    entries=' '.join(map(str,sorted(base)))
    result=subprocess.run([str(here/'exchange-ball')],input=f'{n} {k} {t} {len(base)} {entries}\n',
                          text=True,capture_output=True,timeout=timeout,check=True)
    lines=result.stdout.splitlines()
    assert lines and lines[0].split()[:3]==['distance',str(t),'status'],result.stdout
    status=lines[0].split()[3]
    assert status in {'SAT','UNSAT'}, result.stdout
    sat=status=='SAT'
    if sat:
        assert len(lines)==2 and lines[1].startswith('witness')
        points=list(map(int,lines[1].split()[1:]));s=set(points)
        assert len(points)==len(s)==len(base) and len(s-base)==len(base-s)==t
        assert all(1<=x<=n for x in s) and all(not e<=s for e in edges(k,n))
    return sat,' '.join(lines)+f' seconds {time.monotonic()-start:.3f}'

def control():
    randomizer=random.Random(149119)
    checks=0
    for k in (3,4,5,6):
        for n in (8,10,12,14):
            es=edges(k,n)
            for m in sorted({k-1,n//2,n//2+2,n-1}):
                if m>n: continue
                for _ in range(3):
                    base=set(randomizer.sample(range(1,n+1),m))
                    known={len(base-set(s)) for s in combinations(range(1,n+1),m)
                           if all(not e.issubset(s) for e in es)}
                    for t in range(min(m,n-m)+1):
                        positive,_=run(k,n,t,base,8)
                        assert positive==(t in known),(k,n,m,t,sorted(base),known)
                        checks+=1
    print(f'{checks} exact-distance tests passed, including every returned witness.',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k',type=int,choices=(0,5,6))
    parser.add_argument('distances',type=int,nargs='*')
    parser.add_argument('--timeout',type=int,default=600)
    args=parser.parse_args()
    if args.k==0: control();return
    k=args.k;n={5:119,6:149}[k]
    w=seeds[k,n]
    base={i for i in range(1,n+1) if w>>i&1}
    assert len(base)=={5:70,6:96}[k] and sum(e<=base for e in edges(k,n))==1
    distances=args.distances or list(range(11 if k==5 else 10))
    for t in distances:
        print(f'checking k={k} n={n} exchange distance {t}',flush=True)
        try:
            found,result=run(k,n,t,base,args.timeout)
        except subprocess.TimeoutExpired:
            raise SystemExit(f'No verdict: time limit at distance {t}')
        print(result,flush=True)
        if found:
            raise SystemExit('A verified repair was found')
if __name__=='__main__':main()
