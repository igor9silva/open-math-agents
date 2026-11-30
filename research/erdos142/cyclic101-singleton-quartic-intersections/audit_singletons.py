"""Recompute the affine intersections, normalized sets, and unique restorations.

This uses only arithmetic on ordinary Python sets. Optionally compare
the independent exhaustive 31-point search receipts with the known placements.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

P=101
H={pow(16,k,P) for k in range(25)}
Q={8*x%P for x in H}

def code(points):
    return sum(1<<x for x in points)

def safe(points):
    return all(a==b or (2*b-a)%P not in points or (3*b-2*a)%P not in points
               for a in points for b in points)

def study(rep_source):
    section=rep_source.read_text().split('private def masks : List ℕ := [')[1].split(']')[0]
    masks=[int(s) for s in re.findall(r'\d+',section)]
    if len(masks)!=16:raise ValueError('expected sixteen representatives')
    exceptional=[];by_minimum=[];labelled=set();fixed=set()
    for i,mask in enumerate(masks):
        pts={x for x in range(P) if mask>>x&1}
        if len(pts)!=31 or not safe(pts):raise ValueError('invalid representative')
        histogram=Counter()
        for j in range(4):
            for v in range(P):
                T={(2**j*x+v)%P for x in H}
                cut=T&pts
                histogram[len(cut)]+=1
                if len(cut)<=1:
                    if not cut:raise ValueError('an empty affine quartic intersection')
                    exceptional.append([i,j,v,next(iter(cut))])
        by_minimum.append(min(histogram))
        for u in range(1,P):
            image=frozenset(u*x%P for x in pts)
            for v in range(P):
                copy=frozenset((y+v)%P for y in image)
                hits=Q&copy
                if len(hits)!=1:continue
                if copy in labelled:raise ValueError('repeated affine placement')
                labelled.add(copy)
                site,=hits
                slope=8*pow(site,-1,P)%P
                if slope not in H:raise ValueError('normalizer is not a fourth power')
                model=frozenset(slope*x%P for x in copy)
                if Q&model!={8}:raise ValueError('wrong normalized point')
                fixed.add(model)
    if exceptional!=[[12,0,2,33],[12,1,78,36]] or len(fixed)!=2 or len(labelled)!=50:
        raise ValueError('changed exceptional pairs or orbit multiplicity')
    holes={s-Q for s in labelled}
    if len(holes)!=50:raise ValueError('repeated puncture')
    for s in holes:
        possible=[x for x in range(P) if x not in s and safe(s|{x})]
        if len(possible)!=1 or s|set(possible) not in labelled:raise ValueError('incorrect restoration')
    return dict(representatives=16,templates=404,pairs=6464,labelled_placements=161600,
                exceptional=exceptional,minimum_by_representative=by_minimum,
                singleton_placements=len(labelled),normalized_models=sorted(sorted(s) for s in fixed),
                different_punctures=len(holes),restorations_per_puncture=1)

def check_receipts(folder,expected,words):
    inputs=['one_census.py','one_quartic.cpp','color_extensions.cpp','necklaces.cpp']
    identity=sha256(b''.join((folder/n).read_bytes() for n in inputs)).hexdigest()
    census=json.loads((folder/'singleton-census.json').read_text())
    rows=json.loads((folder/'singleton-parts.json').read_text())
    n=census['parts']
    if sorted(r['part']for r in rows)!=list(range(n)):raise ValueError('incomplete partition')
    words=[(s,w) for s,w in (map(int,x.split()) for x in words.read_text().splitlines()) if s>=10]
    digest=sha256(''.join(f'{s} {w}\n' for s,w in words).encode()).hexdigest()
    counts=Counter(w%n for _,w in words)
    if digest!=census['catalogue_sha256'] or len(set(w for _,w in words))!=97741:raise ValueError('wrong roots')
    found=set()
    for r in rows:
        models={tuple(x) for x in r['models']}
        if (r['words']!=counts[r['part']] or r['fingerprint']!=identity or len(models)!=r['number']
                or len(models)>r['occurrences']):raise ValueError('invalid partition receipt')
        found.update(models)
    if (identity!=census['fingerprint'] or sum(r['words'] for r in rows)!=97741 or
            sum(r['allowed'] for r in rows)!=census['allowed_single_sites'] or
            sum(r['nodes'] for r in rows)!=census['nodes'] or
            sum(r['occurrences'] for r in rows)!=census['occurrences'] or
            sorted([list(s) for s in found])!=census['fixed8_models'] or
            expected['normalized_models']!=census['fixed8_models'] or census['labelled_with_singleton']!=50):
        raise ValueError('census and independent affine enumeration disagree')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('representatives',type=Path)
    parser.add_argument('--record',type=Path)
    parser.add_argument('--census-dir',type=Path)
    parser.add_argument('--words',type=Path)
    a=parser.parse_args()
    result=study(a.representatives)
    if a.census_dir:
        if not a.words:parser.error('--census-dir needs --words')
        check_receipts(a.census_dir,result,a.words)
    if a.record:a.record.write_text(json.dumps(result,indent=2)+'\n')
    print(f"Checked {result['pairs']} affine template intersections, {result['labelled_placements']} placements, "
          f"{result['singleton_placements']} singleton placements and every possible restoration of their punctures.")

if __name__=='__main__':main()
