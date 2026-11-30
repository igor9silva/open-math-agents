"""Check tight window models, compute their orbits, and exclude all of them in SAT."""
from argparse import ArgumentParser
from collections import Counter
from math import gcd
from pathlib import Path
import json

from verify_profile import instance, verify_witness


def points(word):
    return [i for i in range(word.bit_length()) if word>>i&1]


def affine_images(word,m):
    s=points(word)
    for u in range(1,m):
        if gcd(u,m)!=1:
            continue
        # A least word in the cyclic orbit need not contain zero. Instead
        # take a canonical representative among the translates that do.
        for z in s:
            yield sum(1<<((u*(x-z))%m) for x in s)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('modulus',type=int)
    p.add_argument('profile',type=Path)
    p.add_argument('models',type=Path)
    p.add_argument('receipt',type=Path)
    p.add_argument('blocked',type=Path)
    args=p.parse_args()
    lines=args.models.read_text().splitlines()
    if not lines or not lines[-1].startswith('total '):
        raise ValueError('incomplete enumeration')
    width,k,count,nodes=map(int,lines[-1].split()[1:])
    words=[int(line.split()[1]) for line in lines[:-1] if line.startswith('set ')]
    if len(words)!=len(lines)-1 or len(words)!=len(set(words)) or len(words)!=count:
        raise ValueError('inconsistent model count')
    previous=[tuple(map(int,l.split())) for l in args.profile.read_text().splitlines()[:width-1]]
    if [r[0] for r in previous]!=list(range(1,width)) or previous[-1][1]+1!=k:
        raise ValueError('incorrect width sequence')
    cnf=instance(args.modulus,width,[0]+[r[1] for r in previous])
    by_affine,by_reflection=Counter(),Counter()
    for word in words:
        verify_witness(args.modulus,width,k,word)
        if not word&1 or word.bit_length()!=width:
            raise ValueError('minimum window missing an endpoint')
        s=points(word)
        reflected=sum(1<<(width-1-x) for x in s)
        if reflected not in words:
            raise ValueError('missing reflected placement')
        by_reflection[min(word,reflected)]+=1
        by_affine[min(affine_images(word,args.modulus))]+=1
        # The target cardinality is exactly k in the SAT instance.
        cnf.add(*[-x-1 for x in s])
    cnf.output(args.blocked)
    receipt=dict(modulus=args.modulus,width=width,cardinality=k,normalized_count=count,
                 search_nodes=nodes,reflection_orbits=len(by_reflection),affine_orbits=len(by_affine),
                 affine_class_sizes=sorted(by_affine.values()),
                 representatives=[str(w) for w in sorted(by_affine)])
    args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(width,k,count,'placements;',len(by_affine),'affine classes;',len(by_reflection),'reflection classes.')


if __name__=='__main__':main()
