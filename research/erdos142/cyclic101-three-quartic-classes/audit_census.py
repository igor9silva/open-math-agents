"""Compare a complete search with the published representatives and undo the 25 root rotations."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

P=101
FIELD=(1<<P)-1


def residues(word):return {x for x in range(P) if (word>>x)&1}


def mask(xs):return sum(1<<x for x in xs)


def main():
    parser=ArgumentParser(description=__doc__);parser.add_argument('complete',type=Path);parser.add_argument('--output',type=Path)
    args=parser.parse_args();here=Path(__file__).resolve().parent
    census=json.loads(args.complete.read_text());known=json.loads((here/'known-placements.json').read_text())['placements']
    inputs=[here/n for n in ('three_quarters.cpp','color_extensions.cpp','necklaces.cpp','run_three_quarters.py')]
    version=sha256(b''.join(p.read_bytes() for p in inputs)).hexdigest()
    if census['cap']!=25 or census['roots']!=46185 or census['source_sha256']!=version:raise ValueError('unexpected census parameters')
    answers=sorted([r['root'],*r['points']] for r in known)
    if sorted(census['solutions'])!=answers:raise ValueError('finite census differs from reference placements')
    h=[pow(16,j,P) for j in range(25)]
    colors=[{k*x%P for x in h} for k in (1,2,4,8)]
    windows=[{(x+t)%P for x in c} for c in colors for t in range(P)]
    if len({frozenset(s) for s in windows})!=404:raise ValueError('incorrect affine classes')
    expanded={};peaks=[]
    for record in known:
        points=set(record['points']);w=record['root'];index=record['representative_index']
        if len(points)!=31 or 0 in points or [len(points&c) for c in colors]!=[9,9,9,4]:raise ValueError('wrong occupancy')
        if {(record['multiplier']*x+record['translation'])%P for x in residues(record['representative_base'])}!=points:
            raise ValueError('wrong affine placement')
        if any(all((a+j*d)%P in points for j in range(4)) for a in range(P) for d in range(1,P)):
            raise ValueError('four-term progression in witness')
        peak=max(len(c&points) for c in windows);peaks.append(peak)
        if peak!=record['quartic_maximum'] or peak<12:raise ValueError('wrong quartic peak')
        for r in h:
            rotated={r*x%P for x in points};key=mask(rotated)
            if key in expanded:raise ValueError('repeated labelled placement')
            expanded[key]=index
            word=mask(i for i,v in enumerate(h) if v in rotated)
            if word<w or (r==1 and word!=w):raise ValueError('incorrect canonical root')
    if len(expanded)!=225 or sorted(census['quartic_peaks'])!=sorted(peaks):raise ValueError('wrong expanded or peak counts')
    source=(here/'lean'/'Representantes101.lean').read_text()
    match=re.search(r'private def masks : List ℕ := \[(.*?)\]',source,re.S)
    if match is None:raise ValueError('missing published representatives')
    bases=[int(s.strip()) for s in match.group(1).split(',')]
    if len(bases)!=16:raise ValueError('wrong number of representatives')
    known_profile={}
    color_masks=[mask(c) for c in colors]
    for i,base in enumerate(bases):
        sites=residues(base)
        for u in range(1,P):
            word=mask(u*x%P for x in sites)
            for _ in range(P):
                if not word&1 and tuple((word&c).bit_count() for c in color_masks)==(9,9,9,4):
                    if word in known_profile:raise ValueError('repeated affine placement')
                    known_profile[word]=i
                word=((word<<1)&FIELD) | (word>>100)
    if known_profile!=expanded:raise ValueError('independent scan of 161,600 placements disagrees')
    ans=dict(normalized=len(answers),ordered_profile_before_rotations=len(expanded),represented_affine_classes=len(set(expanded.values())),
             normalized_by_representative=dict(sorted(Counter(r['representative_index'] for r in known).items())),
             maximum_affine_quartic_occupancies=dict(sorted(Counter(peaks).items())),roots=census['roots'],nodes=census['nodes'],
             census_source_sha256=version)
    result=json.dumps(ans,indent=2)+'\n';print(result,end='')
    if args.output:args.output.write_text(result)


if __name__=='__main__':main()
