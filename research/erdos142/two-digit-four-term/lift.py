"""Extend two-digit products in Z/(101^2) with an exact scan of mixed progressions."""

import argparse
from collections import Counter
from functools import lru_cache
import heapq
import json
from pathlib import Path
import random


P = 101
N = P * P
ALL = (1 << P) - 1
HERE = Path(__file__).resolve().parent


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def right(mask, shift, width=P):
    shift %= width
    return (mask >> shift) | ((mask & ((1 << shift) - 1)) << (width - shift))


def mask_of(points):
    return sum(1 << x for x in set(points))


def obstructions(low_mask):
    patterns = {x: [] for x in range(P) if not low_mask >> x & 1}
    for d in range(1, (P + 1) // 2):
        for a in range(P):
            residues = [(a + i * d) % P for i in range(4)]
            holes = [i for i in range(4) if residues[i] in patterns]
            if not holes:
                raise ValueError("low digit set contains a progression")
            if len(holes) == 1:
                j = holes[0]
                carries = tuple((a + i * d) // P for i in range(4))
                patterns[residues[j]].append((j, carries))
    return patterns


@lru_cache(maxsize=None)
def permitted(high_mask, j, carries):
    """Allowed high digits at term j for one low progression in positive orientation."""
    forbidden = 0
    for e in range(P):
        possible = ALL
        for i in range(4):
            if i != j:
                possible &= right(high_mask, (i - j) * e + carries[i] - carries[j])
        forbidden |= possible
    return ALL ^ forbidden


def candidates(patterns, high_mask):
    extra = []
    for x, obstructions_at_x in patterns.items():
        allowed = ALL
        for j, carries in obstructions_at_x:
            allowed &= permitted(high_mask, j, carries)
            if not allowed:
                break
        extra.extend(x + P * y for y in members(allowed))
    return extra


def conflicts(base, extra):
    """Find every forbidden subset of the proposed additions using cyclic bit shifts."""
    extra = set(extra)
    field = mask_of(base | extra)
    edges = set()
    for step in range(1, N // 2 + 1):
        starts = field & right(field, step, N) & right(field, 2 * step, N) & right(field, 3 * step, N)
        for a in members(starts):
            edge = frozenset((a + i * step) % N for i in range(4)) & extra
            if len(edge) < 2:
                raise ValueError(f"bad singleton filter at start {a}, step {step}")
            edges.add(edge)
    return sorted(edges, key=lambda e: (len(e), sorted(e)))


def compatible(extra, edges, attempts):
    rng = random.Random(101)
    best = set()
    for turn in range(attempts):
        active = edges.copy()
        selected = set(extra)
        while active:
            score = Counter()
            for edge in active:
                for p in edge:
                    score[p] += 12 // len(edge)
            maximum = max(score.values())
            options = sorted(p for p, value in score.items() if value == maximum)
            p = options[0] if turn == 0 else rng.choice(options)
            selected.remove(p)
            active = [edge for edge in active if p not in edge]
        missing = sorted(set(extra) - selected)
        if turn:
            rng.shuffle(missing)
        for p in missing:
            if all(not (edge - {p}) <= selected for edge in edges if p in edge):
                selected.add(p)
        if len(selected) > len(best):
            best = selected
    return best


def check_pairs(points):
    """A second verifier using actual integer residues and ordered pairs of points."""
    for a in points:
        for b in points:
            if a != b and (2 * b - a) % N in points and (3 * b - 2 * a) % N in points:
                raise ValueError(f"progression starts at {a}, {b}")


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--scales", type=int, default=1)
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument("--attempts", type=int, default=6)
    parser.add_argument("--out", type=Path, default=HERE / "witness.json")
    args = parser.parse_args()
    if not 1 <= args.scales < P or args.top < 1 or args.attempts < 1:
        parser.error("scales must be in [1,100], top and attempts positive")
    profiles = json.loads((HERE / "representatives.json").read_text())
    masks = list(map(int, profiles["representative_masks"]))
    low_tables = [obstructions(low) for low in masks]
    heap = []
    for high_id, high in enumerate(masks):
        for u in range(1, args.scales + 1):
            scaled = mask_of((h * u) % P for h in members(high))
            for low_id, table in enumerate(low_tables):
                extra = candidates(table, scaled)
                rank = (len(extra), low_id, high_id, u, scaled, extra)
                if len(heap) < args.top:
                    heapq.heappush(heap, rank)
                elif rank[:4] > heap[0][:4]:
                    heapq.heapreplace(heap, rank)
            permitted.cache_clear()
        print(f"scanned high representative {high_id}; best raw additions {max(k[0] for k in heap)}", flush=True)
    record = 0
    for total, low_id, high_id, u, scaled, extra in sorted(heap, reverse=True):
        if total < record:
            break
        base = {c + P * h for c in members(masks[low_id]) for h in members(scaled)}
        edges = conflicts(base, extra)
        chosen = compatible(extra, edges, args.attempts)
        if len(chosen) > record:
            result = base | chosen
            check_pairs(result)
            record = len(chosen)
            data = dict(modulus=N, low_id=low_id, high_id=high_id, high_scale=u,
                        low=list(members(masks[low_id])), high=list(members(scaled)),
                        baseline=len(base), individually_feasible=total, conflicts=len(edges),
                        additions=sorted(chosen), size=len(result), points=sorted(result))
            args.out.write_text(json.dumps(data, indent=1) + "\n")
            print(f"verified {len(result)} points: {record} simultaneous additions, "
                  f"{total} singly feasible, {len(edges)} conflicts", flush=True)


if __name__ == "__main__":
    main()
