"""Audit the 7743-window exclusion directly on actual progressions modulo 9777.

This checker uses the separate bitset enumerator for possible single sites.
It builds no projected endpoint or interior constraints when testing pairs.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import argparse
import json
from pathlib import Path

from verify_exception_width import possibilities

P = 3259
MOD = 9777


@lru_cache(None)
def low_support(index):
    D = {0} | {pow(3, index, P) * pow(t, 6, P) % P for t in range(1, P)}
    assert len(D) == 544
    for x in D:
        for y in D:
            if x != y and (2*y-x) % P in D and (3*y-2*x) % P in D:
                raise ValueError("the low support is not progression-free")
    return D


@lru_cache(None)
def clauses_for(index, outside):
    D = low_support(index)
    selected = frozenset(outside)
    retained = {v for v in range(MOD) if v % P in D} | selected
    edges = set()
    for t in outside:
        # Orient the progression so the chosen outsider is first or second.
        # Its next site y belongs to the actual allowed set in both cases.
        for y in retained:
            if y == t:
                continue
            z = (2*y-t) % MOD
            if z not in retained:
                continue
            for w in ((3*y-2*t) % MOD, (2*t-y) % MOD):
                if w in retained:
                    edges.add(frozenset((t,y,z,w)))
    clauses = set()
    for edge in edges:
        # One of these actual sites must be the absent point in its fibre.
        masks = defaultdict(int)
        for v in edge - selected:
            masks[v % P] |= 1 << (v % 3)
        clauses.add(tuple(sorted(masks.items())))
    variables = sorted({r for clause in clauses for r,_ in clause})
    local = {r:i for i,r in enumerate(variables)}
    rewritten = sorted(tuple((local[r],mask) for r,mask in clause) for clause in clauses)
    return variables, rewritten


def possible(domains, clauses, stats):
    stats["decision_nodes"] += 1
    while True:
        pending = []
        changed = False
        for clause in clauses:
            unsettled = []
            for r, mask in clause:
                d = domains[r]
                if d & mask == d:
                    break
                if d & mask:
                    unsettled.append((r,mask))
            else:
                if not unsettled:
                    return False
                if len(unsettled) == 1:
                    r, mask = unsettled[0]
                    domains[r] &= mask
                    changed = True
                else:
                    pending.append(unsettled)
        if not changed:
            break
        clauses = pending
    if not pending:
        return True
    critical = min(map(len,pending))
    frequency = Counter(t for clause in pending if len(clause) == critical for t in clause)
    (r, mask), _ = frequency.most_common(1)[0]
    for selection in (domains[r] & mask, domains[r] & ~mask):
        trial = domains.copy()
        trial[r] = selection
        if possible(trial, pending, stats):
            return True
    return False


def initial_domains(variables, start, width):
    domains = []
    for r in variables:
        missing = [v for v in (r,r+P,r+2*P) if (v-start) % MOD >= width]
        if len(missing)>1:
            raise ValueError("window too short for this audit")
        domains.append(1 << (missing[0] % 3) if missing else 7)
    return domains


def audit(width, rows, count):
    groups = defaultdict(set)
    for index, _, t, s in rows:
        origin = s % P
        groups[index, origin].add((t+origin-s) % MOD)
    seen = set()
    counts = Counter()
    counts["single_placements"] = len(rows)
    counts["groups"] = len(groups)
    for (index, start), outside in sorted(groups.items()):
        for selected in combinations(sorted(outside),count):
            counts["tuples"] += 1
            variables, clauses = clauses_for(index,selected)
            domains = initial_domains(variables, start, width)
            sig = index, selected, bytes(domains)
            if sig in seen:
                counts["repeated_instances"] += 1
                continue
            seen.add(sig)
            if possible(domains,clauses,counts):
                raise ValueError(f"this selection is feasible: {index}, {start}, {selected}")
            counts["excluded_instances"] += 1
    return dict(counts)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width",type=int,nargs="?", default=7743)
    cli.add_argument("--count",type=int,default=2)
    cli.add_argument("--positive",type=Path,help="check a known feasible instance first")
    cli.add_argument("--compare-tsv",type=Path)
    args = cli.parse_args()
    if not 2*P <= args.width <= MOD or args.count < 1:
        cli.error("the supplied width must lie between two and three periods")
    if args.positive:
        model = json.loads(args.positive.read_text())
        vs, rules = clauses_for(model["coset"],tuple(sorted(model["extra"])))
        holes = initial_domains(vs,model["start"],model["width"])
        if not possible(holes,rules,Counter()):
            raise ValueError("the direct checker rejected a known positive example")
    rows = possibilities(args.width)
    if args.compare_tsv:
        other = []
        for line in args.compare_tsv.read_text().splitlines():
            i,x,t,s,w = map(int,line.split())
            if w != args.width:
                raise ValueError("inconsistent comparison width")
            other.append((i,x,t,s))
        if sorted(rows) != sorted(other):
            raise ValueError("different first-stage lists")
    result = audit(args.width,rows,args.count)
    print(json.dumps({"width":args.width,"outsiders":args.count,"excluded":True,"counts":result}),flush=True)


if __name__ == "__main__":
    main()
