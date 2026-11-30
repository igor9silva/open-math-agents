"""Enumerate the order-181 invariant layers and all ordered triples independently."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path

P = 3259
N = 3*P
HERE = Path(__file__).resolve().parent
H = {pow(x,18,P) for x in range(1,P)}
CLASSES = [frozenset((pow(3,j,P)*x)%P for x in H) for j in range(18)] + [frozenset({0})]
assert len(H)==181 and set.union(set(),*CLASSES)==set(range(P))
assert sum(map(len,CLASSES))==P
INDEX = {x:i for i,row in enumerate(CLASSES) for x in row}


@lru_cache(None)
def points(mask):
    return frozenset().union(*(c for j,c in enumerate(CLASSES) if mask>>j&1))


def representatives(mask):
    return [min(row) for i,row in enumerate(CLASSES) if mask>>i&1]


def valid_layer(mask):
    A = points(mask)
    return all((2*b-a)%P not in A or (3*b-2*a)%P not in A
               for a in representatives(mask) for b in A if a != b)


def extend(mask, start, result):
    result.append(mask)
    for j in range(start,len(CLASSES)):
        child = mask | (1<<j)
        if valid_layer(child):
            extend(child,j+1,result)


def forbidden(A,B):
    """For endpoints in A and second site in B, mask the possible third sites."""
    excluded = 0
    for x in representatives(A):
        for y in points(B):
            if (3*y-2*x)%P in points(A):
                excluded |= 1 << INDEX[(2*y-x)%P]
    return excluded


def rotate(m,k):
    lower = m & ((1<<18)-1)
    return (m & (1<<18)) | (((lower<<k) | (lower>>(18-k))) & ((1<<18)-1))


def canonical(t):
    return min(tuple(sorted(rotate(m,k) for m in t)) for k in range(18))


def run():
    layers = []
    extend(0,0,layers)
    lengths = {m:len(points(m)) for m in layers}
    blocked = {(a,b):forbidden(a,b) for a,b in product(layers,repeat=2)}
    sizes = Counter()
    max_size = 0
    maximal = []
    for a,b,c in product(layers,repeat=3):
        if blocked[a,b]&c or blocked[b,c]&a or blocked[c,a]&b:
            continue
        size = lengths[a]+lengths[b]+lengths[c]
        sizes[size] += 1
        if size > max_size:
            max_size, maximal = size, []
        if size == max_size:
            maximal.append((a,b,c))
    rows = Counter(canonical(t) for t in maximal)
    windows = Counter()
    for a,b,c in maximal:
        sets = tuple(points(m) for m in (a,b,c))
        values = [v for v in range(N) if v%P in sets[v%3]]
        largest_gap = max((v-values[i-1])%N for i,v in enumerate(values))
        windows[N-largest_gap+1] += 1
    data = dict(eligible_layers=len(layers),single_layer_sizes=dict(sorted(Counter(lengths.values()).items())),
                ordered_triples_examined=len(layers)**3,free_triples=sum(sizes.values()),
                maximum=max_size,at_maximum=len(maximal),unordered_maxima=len({tuple(sorted(t)) for t in maximal}),
                maximum_orbits=[dict(masks=list(t),size=n) for t,n in sorted(rows.items())],
                minimum_circular_width_among_maxima=min(windows),widths=dict(sorted(windows.items())))
    print(json.dumps(data),flush=True)


if __name__ == "__main__":
    run()
