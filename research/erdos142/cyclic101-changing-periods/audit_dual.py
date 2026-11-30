"""Reconcile the independent enumerations and check each reported construction."""

import argparse
from collections import defaultdict
from itertools import product
import json
from math import comb, gcd
from pathlib import Path


ROOT = Path(__file__).resolve().parent
RECEIPTS = ('independentes-31.txt', 'independentes-30.txt', 'independentes-restauraveis.txt')


def points(word):
    return {i for i in range(word.bit_length()) if word >> i & 1}


def mask(S):
    return sum(1 << x for x in set(S))


def free(S, m):
    return all(a == b or (2*b-a) % m not in S or (3*b-2*a) % m not in S
               for a, b in product(S, repeat=2))


def audit():
    base = json.loads((ROOT/'parents31.json').read_text())
    holes = json.loads((ROOT/'parents30.json').read_text())
    sources = [(0,i,int(w)) for i,w in enumerate(base['representative_masks'])]
    sources += [(1+len(row['restorations']),i,mask(row['points']))
                for i,row in enumerate(holes['models'])]
    assert sources == [tuple(map(int,s.split())) for s in (ROOT/'parents.txt').read_text().splitlines()]
    parents = {(f,i):points(w) for f,i,w in sources}
    sizes = [31,30,30]
    assert all(len(S)==sizes[f] and free(S,101) for (f,i),S in parents.items())
    minima = {}
    for line in (ROOT/'tres.txt').read_text().splitlines():
        if not line.startswith('best '): continue
        f,k,m,width,i,u,z,w = map(int,line.split()[1:])
        S = points(w)
        assert 0 in S and len(S)==k and max(S)+1==width<=m and free(S,m)
        assert S <= {(u*x-z) % 101 for x in parents[f,i]}
        assert (f,k,m) not in minima
        minima[f,k,m] = width
    distribution, four, summary = {}, [], []
    for f, filename in enumerate(RECEIPTS):
        complete, models = {}, defaultdict(set)
        for line in (ROOT/filename).read_text().splitlines():
            tag, *nums = line.split()
            vals = list(map(int,nums))
            if tag == 'coverage':
                n,cuts = vals
                assert n == sum(g==f for g,i in parents) and cuts == n*100*sizes[f]
            elif tag == 'checked':
                m,total,truncated,matching,fallback = vals
                assert total==cuts==truncated+matching+fallback and m not in complete
                complete[m]=vals[1:]
            elif tag == 'solution':
                k,m,w=vals
                S=points(w)
                assert w not in models[k,m] and len(S)==k and 0 in S and max(S)<m and free(S,m)
                models[k,m].add(w)
            else:
                raise ValueError('unexpected search record')
        assert set(complete)==set(range(sizes[f]-3,101))
        for k in range(sizes[f]-3,sizes[f]+1):
            for m in range(k,101):
                width=min((w.bit_length() for w in models[k,m]),default=None)
                assert minima.get((f,k,m))==width, (f,k,m,width,minima.get((f,k,m)))
        # With modulus 101 unchanged, the shortest arc containing k retained
        # points always contains k consecutive points of the ordered parent.
        spans={k:101 for k in range(sizes[f]-3,sizes[f]+1)}
        for (g,i), S in parents.items():
            if g!=f: continue
            for u in range(1,101):
                xs=sorted(u*x%101 for x in S)
                xs+= [x+101 for x in xs]
                for k in spans:
                    spans[k]=min(spans[k],min(xs[j+k-1]-xs[j]+1 for j in range(len(S))))
        assert all(minima[f,k,101]==span for k,span in spans.items())
        summary.append(dict(family=f,parents=n,origins_and_scales=cuts,
                            checked_and_pruned=list(map(sum,zip(*complete.values()))),
                            original_period_widths=spans))
        for (k,m),ws in models.items():
            if ws:
                distribution[f,k,m]=len(ws)
        if f==0:
            assert [(k,m,len(ws)) for (k,m),ws in models.items() if ws]==[(28,99,4)]
            four=sorted(models[28,99])
    exceptional=[]
    all28=[points(w) for w in four]
    for j,S in enumerate(all28):
        # Independent lifting from the listed points; uniqueness also rules
        # out a different parent class containing the same normalized result.
        parents_here=[]
        for (f,i),P in parents.items():
            if f: continue
            for u in range(1,101):
                inv=pow(u,-1,101)
                for z in P:
                    before={(inv*y+z)%101 for y in S}
                    if before<=P: parents_here.append((i,u,z,sorted(P-before)))
        assert len(parents_here)==1 and parents_here[0][0]==11
        orbit=[(u,v) for u in range(1,99) if gcd(u,99)==1 for v in S
               if {(u*x+v)%99 for x in all28[0]}==S]
        assert len(orbit)==1
        plus=[y for y in range(99) if y not in S and free(S|{y},99)]
        assert len(plus)==1
        triples=sum(a!=b and (2*b-a)%101 in S for a,b in product(S,repeat=2))
        exceptional.append(dict(word=str(four[j]),width=max(S)+1,parent=parents_here[0],
                                map_from_first_mod99=orbit[0],addition99=plus[0],ordered_triples101=triples))
    assert [r['ordered_triples101'] for r in exceptional]==[170,170,172,172]
    repairs=[]
    python_rows={r['losses']:r for file in ('reparos-99.json','reparos-99-perdas-5-6.json')
                 for r in json.loads((ROOT/file).read_text())}
    for line in (ROOT/'reparos-cpp.txt').read_text().splitlines():
        r,k,ways,span,norm,root,u,z,leaves,nodes=map(int,line.split())
        S,T=points(root),points(norm)
        assert leaves==comb(28,r) and len(all28[0]-S)==r and len(S)==k and free(S,99)
        assert T=={(u*x-z)%99 for x in S} and 0 in T and max(T)+1==span
        if r in python_rows:
            check=python_rows[r]
            assert (k,ways,span)==(check['maximum'],check['ways'],check['width'])
            P=points(check['untransformed'])
            assert len(all28[0]-P)==r and len(P)==k and free(P,99)
            assert points(check['digits'])=={(check['scale']*x-check['origin'])%99 for x in P}
        repairs.append(dict(losses=r,best=k,ways=ways,width=span,deletion_sets=leaves))
    assert [a['losses'] for a in repairs]==list(range(len(repairs)))
    assert [a['losses'] for a in repairs if a['best']>=30][0]==6
    return dict(cut_coverage=summary,counts_under_101=[
        dict(family=f,size=k,modulus=m,patterns=n) for (f,k,m),n in sorted(distribution.items())],
        exceptional=exceptional,repairs=repairs)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args()
    result=json.loads(json.dumps(audit()))
    path=ROOT/'audit.json'
    if args.record:
        path.write_text(json.dumps(result,indent=2)+'\n')
    else:
        assert result==json.loads(path.read_text())
    print('All cuts, cross-period counts, witnesses, affine types and repair profiles agree.')
