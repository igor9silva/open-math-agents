"""Reproduce the extension table from explicit progression edges and subsets."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

N = 101
FIELD = (1 << N) - 1


def bits(xs):
    return sum(1 << x for x in set(xs))


def rotate(w, by):
    return (w << by) & FIELD | w >> (N - by)


def audit(catalogue, report):
    edges = sorted({bits((a + i*d) % N for i in range(4)) for a in range(N) for d in range(1,N)})
    if len(edges) != 5050:
        raise ValueError("wrong number of undirected progressions")
    patterns = [(int(k),int(w)) for k,w in (line.split() for line in catalogue.read_text().splitlines())]
    if patterns != sorted(set(patterns)):
        raise ValueError("duplicate or unordered catalogue")
    counts = Counter()
    pool_counts = Counter()
    for k,t in patterns:
        if t.bit_count()!=k or min(rotate(t,i) for i in range(N) if rotate(t,i) & 1)!=t:
            raise ValueError("invalid translation representative")
        base = t | rotate(t,1) | rotate(t,2)
        if base.bit_count() != 3*k:
            raise ValueError("overlapping triples")
        missing = {edge & ~base for edge in edges}
        if 0 in missing:
            raise ValueError("forbidden base")
        blocked = sum(w for w in missing if w.bit_count()==1)
        viable = FIELD & ~(base | blocked)
        xs = [i for i in range(N) if viable >> i & 1]
        pool_counts[len(xs)] += 1
        forbidden = [m for m in missing if m & viable == m]
        for n in range(len(xs)+1):
            for added in combinations(xs,n):
                w = bits(added)
                if any(e & w == e for e in forbidden):
                    continue
                a = base | w
                # Count using the actual set of starts; nine-start sets also contain eight-subfamilies.
                hit = bits(x for x in range(N) if all(a >> ((x+j)%N) & 1 for j in range(3)))
                if hit == t:
                    counts[k,a.bit_count()] += 1
    expected = {}
    for line in report.read_text().splitlines():
        if line.startswith("#"):
            continue
        k,n,classes,labelled,w = map(int,line.split())
        if classes * N != labelled or w.bit_count()!=n or any(w & e==e for e in edges):
            raise ValueError("invalid count or witness")
        if sum(all(w >> ((x+j)%N) & 1 for j in range(3)) for x in range(N))!=k:
            raise ValueError("invalid witness statistic")
        expected[k,n] = classes
    if dict(counts)!=expected:
        raise ValueError(f"extension table mismatch: {counts}")
    return counts,pool_counts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path)
    p.add_argument("table",type=Path)
    a = p.parse_args()
    counts,pools = audit(a.catalogue,a.table)
    print("Independently checked every extension.")
    for (k,n),v in sorted(counts.items()):
        print(k,n,v,v*N)
    print("Distribution of individually available extra points:", sorted(pools.items()))
