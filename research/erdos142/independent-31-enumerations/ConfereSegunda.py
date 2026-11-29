"""Compare two searches per slice, including every raw normalized witness and multiplicity."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

from ConfereClasses import P, bitset, least_anchored, paired_radii
from TrocasClasses import load_rows


def expected(rows):
    counts = Counter()
    for points in rows:
        pairs = Counter((a+b) % P for a,b in combinations(points, 2))
        maximum = max(pairs.values())
        assert maximum >= 5
        t = min(7, maximum)
        orbit = {bitset((u*x+v) % P for x in points)
                 for u in range(1, P) for v in range(P)}
        assert len(orbit) == P*(P-1)
        for mask in orbit:
            radii = paired_radii(mask)
            if not radii or radii[0] != 1:
                continue
            for extra in combinations(radii[1:], t-1):
                if least_anchored((1, *extra)):
                    counts[t, extra[0], mask] += 1
    return counts


def verify(directory, counts, partial):
    checked = set()
    totals = {t: Counter() for t in (5,6,7)}
    footer = re.compile(
        r"EXHAUSTED target_size 31 pairs (\d+) visited (\d+) anchored cores (\d+) "
        r"canonical (\d+) extension nodes (\d+) witnesses (\d+)")
    for path in sorted(directory.glob("t*-r*.txt")):
        case = re.fullmatch(r"t([567])-r(\d\d)\.txt", path.name)
        assert case, path
        t, r = map(int, case.groups())
        assert 2 <= r <= 50 and (t,r) not in checked
        checked.add((t,r))
        lines = path.read_text().splitlines()
        mode = "atleast" if t == 7 else "max"
        assert lines[-2] == f"{mode} second range {r} through {r}"
        summary = footer.fullmatch(lines[-1])
        assert summary, (path, lines[-1])
        pairs, visits, roots, canonical, nodes, reported = map(int, summary.groups())
        assert pairs == t
        assert lines[-3] == f"second {r} cores {roots} canonical {canonical} extensions {nodes}"
        actual = Counter()
        for line in lines[:-3]:
            assert line.startswith("WITNESS "), line
            points = list(map(int, line.split()[1:]))
            assert len(set(points)) == len(points) == 31 and min(points)>=0 and max(points)<P
            mask = bitset(points)
            actual[mask] += 1
        assert sum(actual.values()) == reported
        predicted = Counter({m:n for (s,r2,m),n in counts.items() if (s,r2)==(t,r)})
        assert actual == predicted, (path, actual-predicted, predicted-actual)
        totals[t].update(slices=1, visits=visits, anchored=roots, canonical=canonical,
                         extensions=nodes, witnesses=reported)
    missing = {(t,r) for t in (5,6,7) for r in range(2,51)} - checked
    for t, stats in sorted(totals.items()):
        print("pairs", t, " ".join(f"{k} {v}" for k,v in stats.items()))
    print("verified slices", len(checked), "missing", len(missing),
          "full expected raw witness count", sum(counts.values()))
    if missing and not partial:
        raise SystemExit("Incomplete set of independent slices")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("logs", nargs="+", type=Path)
    parser.add_argument("--partial", action="store_true")
    opts = parser.parse_args()
    verify(opts.directory, expected(load_rows(opts.logs)), opts.partial)


if __name__ == "__main__":
    main()
