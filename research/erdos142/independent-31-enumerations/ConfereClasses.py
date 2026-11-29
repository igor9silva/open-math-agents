"""Check each reported orbit and reconstruct its extension multiplicity from scratch."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import re


P = 101


def bitset(points):
    return sum(1 << x for x in points)


def paired_radii(mask):
    return [r for r in range(1, 51) if mask >> r & mask >> (P - r) & 1]


def least_anchored(radii):
    def normalized(r):
        inverse = pow(r, -1, P)
        signed = [other * inverse % P for other in radii]
        return bitset(min(x, P - x) for x in signed)

    return bitset(radii) == min(map(normalized, radii))


def audit(points, occurrences, t):
    assert len(points) == len(set(points)) == 31
    assert min(points) == 0 and max(points) < P
    chosen = set(points)
    for a in points:
        for d in range(1, P):
            assert any((a + j * d) % P not in chosen for j in (1, 2, 3))

    centers = Counter((a + b) % P for a, b in combinations(points, 2))
    maximum = max(centers.values())
    assert (maximum >= 8 if t == 8 else maximum == t)
    orbit = set()
    for u in range(1, P):
        scaled = [u * x % P for x in points]
        for v in range(P):
            orbit.add(bitset((x + v) % P for x in scaled))
    assert len(orbit) == 10100 and min(orbit) == bitset(points)

    total = 0
    for mask in orbit:
        radii = paired_radii(mask)
        if 1 not in radii or len(radii) < t:
            continue
        for extra in combinations(radii[1:], t - 1):
            total += least_anchored((1, *extra))
    assert total == occurrences, (points, total, occurrences)
    return maximum, len(orbit), min(x.bit_length() for x in orbit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="+", type=Path)
    args = parser.parse_args()
    classes, widths = set(), Counter()
    nsets, nrecords = 0, 0
    cases = set()
    header = re.compile(r"size 31 pairs (\d+) mode (max|atleast) anchored (\d+) canonical (\d+) range \[0,(\d+)\)")
    footer = re.compile(r"EXHAUSTED size 31 pairs (\d+) mode (max|atleast) range \[0,(\d+)\) "
                        r"completed (\d+) nodes (\d+) answers (\d+) classes (\d+)")
    for path in args.logs:
        rows = path.read_text().splitlines()
        start = header.fullmatch(rows[0])
        last = footer.fullmatch(rows[-1])
        assert start and last, path
        t = int(start[1])
        assert t in (5,6,7,8) and t not in cases
        cases.add(t)
        assert start[2] == last[2] == ("atleast" if t == 8 else "max")
        assert int(last[1]) == t and int(start[3]) >= int(start[4])
        assert start[4] == start[5] == last[3] == last[4]
        assert int(last[7]) == sum(s.startswith("COUNT ") for s in rows)
        assert int(last[6]) == sum(int(s.split()[1]) for s in rows if s.startswith("COUNT "))
        print("exhausted", t, start[2], "anchored", start[3], "canonical",start[4],
              "extension nodes", last[5], flush=True)
        for line in rows:
            if not line.startswith("COUNT "):
                continue
            raw, *points = map(int, line.split()[1:])
            points = tuple(points)
            assert points not in classes
            classes.add(points)
            maxpairs, labeled, width = audit(points, raw, t)
            widths[width] += 1
            nsets += labeled
            nrecords += raw
            print("checked", hex(bitset(points)), "max pairs", maxpairs,
                  "width", width, "records", raw, flush=True)
    print("affine classes", len(classes), "labeled sets", nsets,
          "extension records", nrecords, "widths", dict(sorted(widths.items())))
    print("all maximum-pair cases covered", cases == {5,6,7,8})


if __name__ == "__main__":
    main()
