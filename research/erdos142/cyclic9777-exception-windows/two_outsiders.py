"""Exhaust all feasible pairs over the six sixth-power cosets modulo 3259.

Each fibre over the fixed support has one missing colour modulo three.
All constraints below are finite tables. The decision procedure uses only
the Python standard library and produces an explicit set on success.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import comb, gcd
from pathlib import Path

P = 3259
M = 3 * P
BITS = (1, 2, 4)
FOLDER = Path(__file__).resolve().parent


@lru_cache(None)
def support(index):
    return frozenset(pow(3, index, P) * pow(a, 6, P) % P for a in range(P))


def window_holes(index, start, width):
    forced = {}
    for r in support(index):
        for x in (r, r + P, r + 2 * P):
            if (x - start) % M >= width:
                if r in forced:
                    raise ValueError("the window must contain at least two sites in each fibre")
                forced[r] = BITS[x % 3]
    return forced


@lru_cache(None)
def single_site(index, x):
    """Progressions with the outsider at an endpoint or at the second place."""
    D = support(index)
    forced = set()
    middle = set()
    for y in D:
        inner = (2 * y - x) % P
        if inner not in D:
            continue
        far = (3 * y - 2 * x) % P
        if far in D:
            forced.add(far)
        back = (2 * x - y) % P
        if back in D:
            middle.add((back, y, inner))
    return tuple(sorted(forced)), tuple(sorted(middle))


@lru_cache(maxsize=16000)
def shared_progressions(a, b):
    """Recover every nonzero step solving (j-i)d = b-a mod M and its reverse."""
    edges = set()
    for i, j in combinations(range(4), 2):
        gap = j - i
        g = gcd(gap, M)
        for x, y in ((a, b), (b, a)):
            if (y - x) % g:
                continue
            mod = M // g
            first = (y - x) // g * pow(gap // g, -1, mod) % mod
            for step in range(first, M, mod):
                if step:
                    edges.add(tuple(sorted({(x + (k - i) * step) % M for k in range(4)})))
    return frozenset(edges)


TERNARY = tuple(tuple((BITS[a], BITS[(2 * c - transformed) % 3], BITS[d])
                       for a, transformed, d in permutations(range(3))) for c in range(3))


@lru_cache(None)
def constraints(index, extras):
    D = support(index)
    fixed = {}
    relations = []
    for t in extras:
        c = t % 3
        ends, middle = single_site(index, t % P)
        for r in ends:
            if r in fixed and fixed[r] != BITS[c]:
                return None
            fixed[r] = BITS[c]
        relations.extend((triple, TERNARY[c]) for triple in middle)
    interactions = set().union(*(shared_progressions(a,b) for a,b in combinations(extras,2)))
    for edge in interactions:
        retained = [t for t in edge if t not in extras]
        if any(t % P not in D for t in retained):
            continue
        variables = tuple(sorted({t % P for t in retained}))
        allowed = tuple(tuple(BITS[h] for h in row) for row in product(range(3), repeat=len(variables))
                        if any(row[variables.index(t % P)] == t % 3 for t in retained))
        if not allowed:
            return None
        relations.append((variables, allowed))
    variables = tuple(sorted(set(fixed).union(*(row for row, _ in relations))))
    idx = {r: i for i, r in enumerate(variables)}
    local = tuple((tuple(idx[r] for r in row), allowed) for row, allowed in relations)
    return variables, tuple(fixed.get(r, 7) for r in variables), local


def assign(domains, relations, stats):
    """Drop unsupported values, then branch exhaustively on one unsettled variable."""
    stats["search_nodes"] += 1
    changed = True
    while changed:
        changed = False
        for indices, allowed in relations:
            supported = [0] * len(indices)
            for row in allowed:
                if all(domains[i] & h for i, h in zip(indices, row)):
                    for j, h in enumerate(row):
                        supported[j] |= h
            if not all(supported):
                return None
            for i, mask in zip(indices, supported):
                if domains[i] != mask:
                    domains[i] = mask
                    changed = True
    unsettled = [i for i, mask in enumerate(domains) if mask not in BITS]
    if not unsettled:
        return domains
    branch = min(unsettled, key=lambda i: domains[i].bit_count())
    for bit in BITS:
        if domains[branch] & bit:
            trial = domains.copy()
            trial[branch] = bit
            found = assign(trial, relations, stats)
            if found is not None:
                return found
    return None


def inspect(index, start, width, extras, pinned, previously_excluded, stats):
    shape = constraints(index, extras)
    if shape is None:
        stats["inconsistent_pair"] += 1
        return None
    variables, pins, relations = shape
    domains = [pin & pinned.get(r, 7) for r, pin in zip(variables, pins)]
    if 0 in domains:
        stats["window_conflict"] += 1
        return None
    key = index, extras, bytes(domains)
    if key in previously_excluded:
        stats["repeated_signature"] += 1
        return None
    assignment = assign(domains, relations, stats)
    if assignment is None:
        stats["table_conflict"] += 1
        previously_excluded.add(key)
        return None
    holes = {**pinned, **dict(zip(variables, assignment))}
    absolute = set(extras)
    for r in support(index):
        absent = holes.get(r, 1)
        absolute.update(v for v in (r, r + P, r + 2 * P) if BITS[v % 3] != absent)
    points = sorted((v - start) % M for v in absolute)
    if len(points) != 1088+len(extras) or points[-1] >= width:
        raise ValueError("invalid reconstruction")
    S = set(points)
    for x in points:
        for y in points:
            if x != y and (2*y-x) % M in S and (3*y-2*x) % M in S:
                raise ValueError(f"reconstructed progression at {x}, {y}")
    offset = points[0]
    return dict(modulus=M, size=len(points), width=points[-1]-offset+1, start=(start+offset) % M,
                coset=index, extra=list(extras), points=[v-offset for v in points])


def scan(width, placements, count=2):
    groups = defaultdict(set)
    stats = Counter()
    for index, low, v, start in placements:
        origin = start % P
        if not (v % P == low and v % 3 == 0 and (v-start) % M < width and low not in support(index)):
            raise ValueError("invalid normalized placement")
        groups[index, origin].add((v+origin-start) % M)
        stats["individual_placements"] += 1
    stats["groups"] = len(groups)
    stats["possible_tuples"] = sum(comb(len(s),count) for s in groups.values())
    exclusions = set()
    for (index, start), extras in sorted(groups.items(), key=lambda row: (-len(row[1]), row[0])):
        if len(extras) < count:
            continue
        pinned = window_holes(index, start, width)
        for chosen in combinations(sorted(extras), count):
            stats["checked_tuples"] += 1
            witness = inspect(index, start, width, chosen, pinned, exclusions, stats)
            if witness is not None:
                return dict(width=width, counts=dict(stats), status="witness"), witness
    if stats["possible_tuples"] != stats["checked_tuples"]:
        raise ValueError("incomplete tuple enumeration")
    return dict(width=width, counts=dict(stats), status="excluded"), None


def read_tsv(filename, width):
    rows = []
    for line in Path(filename).read_text().splitlines():
        index, x, v, s, w = map(int, line.split())
        if w != width:
            raise ValueError("unexpected width in placement list")
        rows.append((index, x, v, s))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("placements", type=Path)
    parser.add_argument("--witness", type=Path)
    parser.add_argument("--count", type=int, default=2)
    args = parser.parse_args()
    if args.count < 1:
        parser.error("positive number of outsiders is required")
    report, witness = scan(args.width, read_tsv(args.placements, args.width), args.count)
    print(json.dumps(report), flush=True)
    if witness:
        print("checked witness width", witness["width"], flush=True)
        if args.witness:
            args.witness.write_text(json.dumps(witness, separators=(",", ":")) + "\n")
