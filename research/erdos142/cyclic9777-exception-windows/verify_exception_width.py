"""Rule out a 7317-site window in the two-per-residue plus one outsider family.

Every integer bit position stands for a possible circular window origin.
The search intersects necessary masks independently of the witness producer.
"""
from itertools import permutations


P = 3259
N = 3*P


def arc(start, length):
    full = (1 << N) - 1
    a = start % N
    word = (1 << length)-1
    return ((word << a) | (word >> (N-a))) & full


def possibilities(width):
    # A site z occurs in the windows with origins z-width+1 through z.
    contains = [arc(z-width+1, width) for z in range(N)]
    loc = [[next(z for z in (r,r+P,r+2*P) if z%3 == h) for h in range(3)] for r in range(P)]
    row = [[contains[loc[r][(h+1)%3]] & contains[loc[r][(h+2)%3]] for h in range(3)]
           for r in range(P)]
    powers = {pow(v,6,P) for v in range(1,P)}
    cosets = [{pow(3,i,P)*t%P for t in powers} for i in range(6)]
    assert set.union(*cosets) == set(range(1,P)) and sum(map(len,cosets)) == P-1
    survivors = []
    for i, coset in enumerate(cosets):
        D = coset | {0}
        after_ends = 0
        after_middle = 0
        for x in range(P):
            if x in D:
                continue
            # Translate by a multiple of P to put the outsider at CRT colour 0.
            possible = contains[loc[x][0]]
            forced = {(3*y-2*x)%P for y in D
                      if (2*y-x)%P in D and (3*y-2*x)%P in D}
            for r in forced:
                possible &= row[r][0]
                if not possible:
                    break
            after_ends += possible.bit_count()
            if not possible:
                continue
            # The projected progression is (u,x,v,w). For the three possible
            # lifts of u, its CRT coordinates are (a,0,-a,a). The three original
            # holes must therefore cover all three choices of a.
            for u in D:
                v,w = (2*x-u)%P,(3*x-2*u)%P
                if v not in D or w not in D:
                    continue
                cover = 0
                for hu, neg_hv, hw in permutations(range(3)):
                    hv = (-neg_hv)%3
                    if (hu and u in forced) or (hv and v in forced) or (hw and w in forced):
                        continue
                    cover |= row[u][hu] & row[v][hv] & row[w][hw]
                possible &= cover
                if not possible:
                    break
            after_middle += possible.bit_count()
            while possible:
                bit = possible & -possible
                survivors.append((i,x,loc[x][0],bit.bit_length()-1))
                possible ^= bit
        print(f"width {width}, coset {i}: {after_ends} placements pass the endpoint constraints, "
              f"{after_middle} pass the interior constraints",flush=True)
    return survivors


if __name__ == "__main__":
    assert possibilities(7317) == []
    assert possibilities(7318) == [(2,964,7482,7135), (5,2295,2295,5102)]
    print("No placement at width 7317. Two placements survive at width 7318.")
