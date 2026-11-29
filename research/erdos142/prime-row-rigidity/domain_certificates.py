"""Search partial row domains for a small proof made entirely of arithmetic progressions."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import isqrt
from pathlib import Path
from random import Random
import argparse, json, time

def bits(mask):
    while mask:
        low=mask & -mask
        yield low.bit_length()-1
        mask ^= low

@cache
def profiles(p,n,maximum):
    if n == 0:
        return [()]
    ls=[]
    def go(xs, flat):
        if len(xs)==n:
            ls.extend(tuple(x-sh for x in xs) for sh in range(xs[-1]))
            return
        for c in range(1,xs[-1]+1):
            run=flat+1 if c==xs[-1] else 1
            if run>maximum:
                continue
            for k in range(1,len(xs)+1):
                gap=xs[-k]-c
                if gap%k or any((k*p-gap)%d==0 for d in range(k+1,n+1)):
                    break
            else:
                go(xs+[c],run)
    go([p],1)
    return ls

def structure(p,a,b):
    out=[]
    i=0
    while i<p:
        extras=int(a==i)+int(b==i)
        if i==p-1 or extras:
            if i==p-1 and extras==0:
                break
            out.append((i,1,extras+int(i<p-1)))
            i+=1
        else:
            end=i+1
            while end<p-1 and end not in (a,b):
                end+=1
            out.append((i,end-i,0))
            i=end
    return out

class Segment:
    def __init__(self,game,pos,length,degree):
        p=game.p
        if degree:
            local=[sum(1<<i for i in s) for s in combinations(range(p if pos<p-1 else 3),degree)]
        else:
            local=[sum(1<<(i*p+c-1) for i,c in enumerate(v)) for v in profiles(p,length,game.cap)]
        self.options=[v<<(pos*p) for v in local]
        self.site_mask=sum(1<<i for i in range(pos*p,min(game.n,(pos+length)*p)))
        self.supp={}
        self.whole=(1<<len(local))-1
        self.opt_hits=[]
        self.cache={}
        self.edges=game.edges
        for k,value in enumerate(self.options):
            z=0
            for x in bits(value):
                self.supp[x]=self.supp.get(x,0)|(1<<k)
                z |= game.through[x]
            self.opt_hits.append(z)
    def support(self,i):
        found=self.cache.get(i)
        if found is not None:
            return found
        ans=0
        for x in bits(self.edges[i][2]&self.site_mask):
            ans |= self.supp.get(x,0)
        self.cache[i]=ans
        return ans

class Game:
    def __init__(self,p,cap,inspect):
        self.p=p
        self.n=n=p*(p-1)+3
        self.cap=cap
        self.inspect=inspect
        self.edges=[]
        self.through=[0]*n
        self.nodes=0
        self.maxdepth=0
        for d in range(1,(n-1)//(p-1)+1):
            for a in range(n-(p-1)*d):
                self.edges.append((a+1,d,sum(1<<(a+k*d) for k in range(p))))
        Random(20261129).shuffle(self.edges)
        self.universe=(1<<len(self.edges))-1
        for i,(_,_,mask) in enumerate(self.edges):
            for x in bits(mask):
                self.through[x] |= 1<<i
        self.segments={}
    def segment(self,k):
        if k not in self.segments:
            self.segments[k]=Segment(self,*k)
        return self.segments[k]
    def solve(self,layout):
        if any(not profiles(self.p,n,self.cap) for _,n,q in layout if q==0):
            return []
        groups=[self.segment(k) for k in layout]
        proof=[]
        def go(ds,depth):
            self.nodes+=1
            self.maxdepth=max(self.maxdepth,depth)
            if not all(ds):
                return
            first=[(m&-m).bit_length()-1 for m in ds]
            covered=0
            for j,i in enumerate(first):
                covered |= groups[j].opt_hits[i]
            misses=self.universe&~covered
            if not misses:
                raise ValueError(('transversal',self.p,layout,[groups[j].options[i] for j,i in enumerate(first)]))
            best=(len(ds)+1,10000)
            best_can=None
            for k,edge in enumerate(bits(misses)):
                can=[g.support(edge)&v for g,v in zip(groups,ds)]
                count=sum(bool(c) for c in can)
                score=(count,sum(c.bit_count()/v.bit_count() for c,v in zip(can,ds) if c))
                if score<best:
                    best,best_can,chosen=score,can,edge
                    if not count: break
                if k+1>=self.inspect: break
            start,d,_=self.edges[chosen]
            proof.append([start,d])
            live=list(ds)
            for j,m in enumerate(best_can):
                if m:
                    child=live.copy()
                    child[j]=m
                    go(child,depth+1)
                    live[j]&=~m
                    if not live[j]: break
        go([g.whole for g in groups],0)
        return proof

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('p',type=int)
    parser.add_argument('file',type=Path)
    parser.add_argument('--inspect',type=int,default=120)
    args=parser.parse_args()
    cap={5:4,7:6,11:10,13:10,17:10,19:11,23:11,29:12,31:12,37:12}[args.p]
    game=Game(args.p,cap,args.inspect)
    start=time.monotonic()
    cases=total=0
    with args.file.open('w') as out:
        for a,b in combinations_with_replacement(range(args.p),2):
            layout=structure(args.p,a,b)
            proof=game.solve(layout)
            print(json.dumps([a,b,proof],separators=(',',':')),file=out)
            cases+=1;total+=len(proof)
    print('prime',args.p,'cases',cases,'progressions',total,'depth',game.maxdepth,'seconds',round(time.monotonic()-start,1),flush=True)
