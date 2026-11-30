"""Recover the exceptional incidence graph from affine coordinates and the search data."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import re

P = 101
H = {pow(16,k,P) for k in range(25)}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('--record',type=Path)
    a = parser.parse_args()
    folder = a.folder
    data = json.loads((folder/'singleton-census.json').read_text())
    known = json.loads((folder/'affine-audit.json').read_text())
    if known['exceptional'] != [[12,0,2,33],[12,1,78,36]]:
        raise ValueError('changed exceptional templates')
    source=(folder/'lean'/'Representantes101.lean').read_text()
    region=source.split('private def masks : List ℕ := [')[1].split(']')[0]
    word=int(re.findall(r'\d+',region)[12])
    base={x for x in range(P) if word>>x&1}
    cosets=[{(1<<j)*h%P for h in H} for j in range(4)]
    index={x:j for j,C in enumerate(cosets) for x in C}
    blocks={(j,b):frozenset((h+b)%P for h in C) for j,C in enumerate(cosets) for b in range(P)}
    if len(set(blocks.values()))!=404:raise ValueError('repeated indexed template')
    q=blocks[3,0]
    singles={frozenset(h*x%P for x in m) for h in H for m in data['fixed8_models']}
    seen=set(); unordered=set(); sets=set(); marked=set();degree=Counter();orient=Counter()
    fixed_sites=Counter();with_q=set();adjacency=defaultdict(set)
    for u in range(1,P):
        j=index[u]
        for v in range(P):
            left=(j,(2*u+v)%P)
            right=((j+1)%4,(78*u+v)%P)
            edge=frozenset((left,right))
            x=(33*u+v)%P
            y=(36*u+v)%P
            pts=frozenset((u*z+v)%P for z in base)
            if (edge in unordered or pts in sets or (x,y) in marked or
                    pts & blocks[left]!={x} or pts & blocks[right]!={y}):
                raise ValueError('non-simple edge or wrong distinguished site')
            unordered.add(edge);seen.add((left,right));sets.add(pts);marked.add((x,y))
            degree.update((left,right));orient[left,'out']+=1;orient[right,'in']+=1
            adjacency[left].add(right);adjacency[right].add(left)
            if (3,0) in edge:
                with_q.add(pts);fixed_sites[next(iter(pts&q))]+=1
    expected={((j,b),((j+1)%4,(b+76*u)%P)) for j,C in enumerate(cosets)
              for b in range(P) for u in C}
    if (expected!=seen or with_q!=singles or len(unordered)!=10100 or len(degree)!=404
            or set(degree.values())!={50} or set(orient.values())!={25}
            or set(fixed_sites)!=q or set(fixed_sites.values())!={2}
            or marked!={(i,j) for i in range(P) for j in range(P) if i!=j}):
        raise ValueError('affine graph count disagrees with the singleton census')
    # Calculate connectedness and distances directly on the 404 concrete vertices.
    layer={(0,0)};visited=set(layer);sizes=[]
    while layer:
        sizes.append(len(layer))
        layer={q for p in layer for q in adjacency[p]}-visited
        visited.update(layer)
    if len(visited)!=404:raise ValueError('disconnected graph')
    receipt={'templates':404,'edges':len(unordered),'neighbours_per_template':50,
             'incoming':25,'outgoing':25,'singleton_sets_per_fixed_site_and_template':2,
             'ordered_distinguished_site_pairs':len(marked),
             'distance_layers_from_template_0_0':sizes,
             'parameters':{'source_center':2,'target_center':78,'source_site':33,'target_site':36,
                           'center_difference':76,'site_difference':3}}
    if a.record:a.record.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))

if __name__=='__main__':main()

