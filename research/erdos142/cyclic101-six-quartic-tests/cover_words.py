"""Verify the quartic projections independently and minimize the number of tests."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path


def independent(catalogue):
    p=101
    squares={x*x%p for x in range(1,p)}
    fourths=[pow(16,k,p) for k in range(25)]
    field=(1<<25)-1
    found=defaultdict(set)
    if {r*h%p for r in (1,2,4,8) for h in fourths}!=set(range(1,p)):
        raise ValueError('incomplete multiplicative orbit decomposition')
    for model,base in enumerate(catalogue['models']):
        points={x for x in range(p) if base>>x&1}
        for centre in range(p):
            for r in (1,2,4,8):
                q=sum((centre+r*x)%p in points for x in squares)
                if q<18:continue
                word=sum(1<<j for j,x in enumerate(fourths) if (centre+r*x)%p in points)
                if word.bit_count()<9:continue
                rotations=[(word>>j)|((word<<(25-j))&field) for j in range(25)]
                best=min(rotations)
                for j,test in enumerate(rotations):
                    if test!=best:continue
                    u=pow(r*fourths[j],-1,p)
                    v=-u*centre%p
                    actual=sum(1<<((u*x+v)%p) for x in points)
                    found[best].add((model,u,v,q,actual))
    expected={int(w):{(x['model'],x['multiplier'],x['shift'],x['squares'],int(x['mask'])) for x in rs}
              for w,rs in catalogue['by_word'].items()}
    if dict(found)!=expected:
        raise ValueError('the 404 placements and the full affine traversal disagree')


def minimum_cover(catalogue,forest):
    costs={r['word']:r['leaves'] for r in forest['per_word']}
    sets={int(w):{r['model'] for r in rows} for w,rows in catalogue['by_word'].items()}
    masks={}
    for w,ss in sets.items():
        m=sum(1<<i for i in ss)
        if m not in masks or (costs[w],w)<masks[m]:
            masks[m]=costs[w],w
    full=(1<<16)-1
    def solve(by_leaves):
        dp={0:(0,0,())}
        for state in range(full):
            if state not in dp:continue
            n,t,words=dp[state]
            for m,(cost,w) in masks.items():
                new=state|m
                if new==state:continue
                proposal=(n+(cost if by_leaves else 1),t+(1 if by_leaves else cost),words+(w,))
                if new not in dp or proposal<dp[new]:dp[new]=proposal
        return dp[full][2]
    chosen=solve(False)
    light=solve(True)
    # Each word reaches at most one class in the packing, a short certificate
    # that fewer than len(chosen) words cannot cover all sixteen classes.
    forbidden={tuple(sorted(pair)) for ss in sets.values() for pair in combinations(ss,2)}
    separated=[row for row in combinations(range(16),len(chosen))
               if all(pair not in forbidden for pair in combinations(row,2))]
    if not separated:raise ValueError('no matching packing lower bound')
    packing=separated[0]
    if any(len(ss.intersection(packing))>1 for ss in sets.values()):
        raise ValueError('invalid packing')
    def details(words):
        return [dict(word=w,classes=sorted(sets[w]),leaves=costs[w],
                     completions=len(catalogue['by_word'][str(w)])) for w in words]
    witnesses=[]
    for i in range(16):
        for w in chosen:
            configs=[x for x in catalogue['by_word'][str(w)] if x['model']==i]
            if configs:
                witnesses.append(dict(word=w,**configs[0]))
                break
        else:raise ValueError('uncovered representative')
    return dict(model_count=16,words=len(sets),placements=sum(len(x) for x in catalogue['by_word'].values()),
                incidence_histogram=dict(sorted(Counter(len(s) for s in sets.values()).items())),
                minimum=len(chosen),cover=details(chosen),packing=list(packing),maximum_packings=len(separated),
                least_leaf_cover=details(light),witnesses=witnesses)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('catalogue',type=Path)
    p.add_argument('forest_receipt',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    catalogue=json.loads(a.catalogue.read_text())
    independent(catalogue)
    result=minimum_cover(catalogue,json.loads(a.forest_receipt.read_text()))
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print('Independent orbit counts agree. Minimum tests:',result['minimum'],'packing:',result['packing'])


if __name__=='__main__':main()
