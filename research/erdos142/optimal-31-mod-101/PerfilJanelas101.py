"""Compute the best overlap with each partial period over the supplied affine classes."""

from argparse import ArgumentParser
from pathlib import Path

from TrocasClasses import P, load_rows


def best_windows(rows):
    # Placing the first of m consecutive marks at zero minimizes the width
    # needed for those m marks. Store a witnessing affine image in each case.
    entries = [(0,0,1,0)] + [(P+1,0,1,0) for _ in range(31)]
    for i, points in enumerate(rows):
        assert len(points) == 31
        for u in range(1, P):
            run = sorted(u*x % P for x in points)
            extended = run + [x+P for x in run]
            for a, start in enumerate(run):
                for n in range(1,32):
                    item = (extended[a+n-1]-start+1,i,u,-start % P)
                    entries[n] = min(entries[n], item)
    h = [max(n for n,w in enumerate(entries) if w[0] <= t) for t in range(P+1)]
    return entries, h


def verify_direct(rows, predicted):
    maximum = [0]*(P+1)
    prefixes = [(1<<j)-1 for j in range(P+1)]
    for points in rows:
        for u in range(1,P):
            mask = sum(1 << (u*x % P) for x in points)
            for _ in range(P):
                for j, prefix in enumerate(prefixes):
                    count = (mask & prefix).bit_count()
                    if count > maximum[j]:
                        maximum[j] = count
                mask = ((mask << 1) & prefixes[-1]) | (mask >> (P-1))
    assert maximum == predicted


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="+", type=Path)
    args = parser.parse_args()
    rows = load_rows(args.logs)
    entries, h = best_windows(rows)
    verify_direct(rows, h)
    for n, (w,i,u,v) in enumerate(entries):
        assert sum((u*x+v)%P < w for x in rows[i]) == n
        print("marks", n, "width",w,"representative",i+1,"scale",u,"shift",v)
    print("prefix occupancy", *h)
    raw = max(min(t,30)-v for t,v in enumerate(h))
    print("sufficient r4(q), raw cardinality bound", raw)
    # Subadditivity and r4(32) <= 18 yield an unconditional upper bound
    # for the in-prefix count of a support with at most 30 residues.
    block = [min(30, 18*(t//32) + min(t%32,18)) for t in range(P+1)]
    # Include the simpler upper bound 18 on any partial window of length <32.
    sharp = max(a-b for a,b in zip(block,h))
    print("sufficient r4(q) using the checked interval bound r4(32)<=18", sharp)
    print("overlap extremes verified by direct enumeration of all affine images")


if __name__ == "__main__":
    main()
