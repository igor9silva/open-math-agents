"""Exhaust all extensions after a bounded number of losses from the exceptional 99-set."""

import argparse
from itertools import combinations
import json
from math import gcd
from pathlib import Path


MODULUS = 99
FIRST = 75607946709985688461963


def sites(word):
    while word:
        b = word & -word
        yield b.bit_length() - 1
        word ^= b


def progressions(m):
    return {sum(1 << x for x in {(a + j * d) % m for j in range(4)})
            for a in range(m) for d in range(1, m)}


def compact(word, m):
    best = None
    for u in range(1, m):
        if gcd(u, m) != 1:
            continue
        scaled = sorted((x * u) % m for x in sites(word))
        for i, origin in enumerate(scaled):
            width = (scaled[i-1] - origin) % m + 1
            if best is None or width < best[0]:
                bits = sum(1 << ((x-origin) % m) for x in scaled)
                best = (width, bits, u, origin)
    return best


def survey(radius, m=MODULUS, initial=FIRST, first_loss=0):
    edges = progressions(m)
    assert not any(e & initial == e for e in edges)
    orig = tuple(sites(initial))
    rest = [x for x in range(m) if not (initial >> x & 1)]
    through = [[e ^ (1 << x) for e in edges if e >> x & 1] for x in range(m)]
    # Initially forbidden additions can be tested using only those incident
    # progressions whose other sites are all in the original set.
    blocking = {x: [f for f in through[x] if initial & f == f] for x in rest}
    result = []
    for r in range(first_loss,radius+1):
        maximum = 0
        winners = []
        branches = 0

        def extend(word, candidates):
            nonlocal maximum, winners, branches
            branches += 1
            n = word.bit_count()
            if n > maximum:
                maximum, winners = n, []
            if n == maximum:
                winners.append(word)
            for i, x in enumerate(candidates):
                if n + len(candidates) - i < maximum:
                    break
                new = word | 1 << x
                later = [y for y in candidates[i+1:]
                         if not any((f & new) == f for f in through[y])]
                extend(new, later)

        for deleted in combinations(orig, r):
            loss = sum(1 << x for x in deleted)
            eligible = [x for x in rest if all(f & loss for f in blocking[x])]
            extend(initial ^ loss, eligible)
        assert len(winners) == len(set(winners))
        best, original = min((compact(w, m), w) for w in winners)
        row = dict(losses=r, maximum=maximum, ways=len(winners), nodes=branches,
                   width=best[0], digits=best[1], scale=best[2], origin=best[3],
                   untransformed=original)
        result.append(row)
        print(r, maximum, len(winners), best[0], branches, flush=True)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('radius', type=int, choices=range(8))
    parser.add_argument('out', type=Path)
    parser.add_argument('--first-loss', type=int, default=0)
    args = parser.parse_args()
    if not 0 <= args.first_loss <= args.radius:
        parser.error('first loss must lie between 0 and the maximum loss')
    args.out.write_text(json.dumps(survey(args.radius, first_loss=args.first_loss), indent=2)+'\n')
