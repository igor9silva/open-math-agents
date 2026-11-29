"""Finite arithmetic checks of identities used in the prime-row rigidity proof."""
from math import isqrt
from itertools import product

def main():
    rotations = 0
    for d in range(1, 66):
        mask = (1 << d) - 1
        for length in range(d+1):
            interval = (1 << length) - 1
            for shift in range(d):
                complement = mask ^ interval
                moved = ((complement << shift) | (complement >> (d - shift))) & mask
                assert (moved & interval).bit_count() == min(length, d-length, shift, d-shift)
                rotations += 1
    print('Exact interval-rotation identity:', rotations, 'triples.')
    arrays = 0
    for length in range(1, 9):
        # Nonincreasing arrays are determined by an ordered multiset.
        from itertools import combinations_with_replacement
        for seq in combinations_with_replacement(range(1, 12), length):
            col=seq[::-1]
            p=11
            hits=[p*i+c for i,c in enumerate(col)]
            covers=all(len({x % d for x in hits[i:i+d]})==d
                       for d in range(1,length+1) for i in range(length-d+1))
            if not covers: continue
            arrays+=1
            assert all((col[i]-col[j])%(j-i)==0 for i in range(length) for j in range(i+1,length))
    print('Complete singleton-row residue tests:', arrays, 'eligible arrays.')
    cases=0
    for p in (3,5,7,11,13,17,19,23,29,31):
        for d in range(1,p):
            sites=p*(p-1)+3
            for x in range(1,sites+1):
                q=min((x-1)//d,p-1); start=x-q*d
                assert start>=1 and start+(p-1)*d<=sites
                assert len({(start+i*d)%p for i in range(p)})==p
                cases+=1
    print('Progressions through a specified site:',cases,'cases.')
    for p,j in product(range(2,501),range(1,24)):
        t=isqrt(p)
        if t*t<p:t+=1
        if j<=t:assert 8*j*(t+j+1)+2*j+2<=40*j*t
    print('Constants checked on the finite ranges above.')
if __name__=='__main__':main()
