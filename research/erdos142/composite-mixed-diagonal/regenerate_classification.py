"""Regenerate every separation certificate in the complete optimizer proof.

Each output action is a progression (start,step) or, at step zero, the
index of a listed witness to exclude. The Lean kernel independently proves
that these actions exhaust the domains of all possible unlisted solutions.
"""
import argparse
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import re

from separation_domains import Game, bits, structure
from verify_classification import EXTRA

ROOT = Path(__file__).resolve().parent
CUTOFF = {7:20, 13:11, 19:12, 23:14, 31:13, 37:13}

def solve(game, layout, sample):
    groups = [game.segment(k) for k in layout]
    cache = [{} for _ in groups]
    proof = []

    def incidence(j, values):
        if values in cache[j]:
            return cache[j][values]
        any_hit, every_hit = 0, game.universe
        for index in bits(values):
            hit = groups[j].opt_hits[index]
            any_hit |= hit
            every_hit &= hit
        cache[j][values] = any_hit, every_hit
        return any_hit, every_hit

    def visit(domains):
        if not all(domains):
            return
        possible = [incidence(j,v) for j,v in enumerate(domains)]
        seen = double = triple = forced = 0
        for can,must in possible:
            triple |= double & can
            double |= seen & can
            seen |= can
            forced |= must
        missed = game.universe & ~seen
        if missed:
            edge = (missed & -missed).bit_length()-1
            proof.append(game.edges[edge][:2])
            return
        live = game.universe & ~forced
        if not live:
            raise ValueError(("surviving product of segments",layout,domains))
        candidates = (live & ~double) or (live & ~triple) or live
        sizes = [s.bit_count() for s in domains]
        best = None
        for count,edge in enumerate(bits(candidates)):
            masks = [g.support(edge) & s for g,s in zip(groups,domains)]
            fractions = [v.bit_count()/m for v,m in zip(masks,sizes) if v]
            score = (len(fractions),1-prod(1-v for v in fractions),max(fractions))
            if best is None or score < best:
                best = score
                choice = edge
                filtered = masks
            if count+1>=sample:
                break
        proof.append(game.edges[choice][:2])
        remaining = list(domains)
        for i, mask in enumerate(filtered):
            if mask:
                child = remaining.copy()
                child[i]=mask
                visit(child)
                remaining[i] &= ~mask
                if not remaining[i]:
                    break

    visit([g.whole for g in groups])
    return proof

def embedded(lean_dir, p):
    prefix = "ArvoreDosOtimos" if p in (7, 13) else "CortesCompactosDosOtimos"
    proofs = {}
    for path in lean_dir.glob(f"{prefix}{p}Parte*.lean"):
        sections = re.split(r"private theorem case_(\d+)_(\d+) :", path.read_text())[1:]
        for a, b, body in zip(sections[::3], sections[1::3], sections[2::3]):
            match = re.search(r" (\d+) (0x[0-9a-f]+)=true\)", body)
            if match is None or (int(a), int(b)) in proofs:
                raise ValueError(f"Invalid certificate in {path.name}, pair {(a, b)}")
            length, code = int(match[1]), int(match[2], 16)
            actions = []
            for _ in range(length):
                actions.append([code & 2047, (code >> 11) & 63])
                code >>= 17
            if code:
                raise ValueError("Trailing encoded actions")
            proofs[int(a), int(b)] = actions
    return proofs


def check(p, lean_dir):
    k = p + 2
    n = p * (p + 1) + 2
    known = [[3-c+j*p] + [c+i*p for i in range(1, p+1)]
             for c in (1, 2) for j in range(p+2)]
    known.extend(EXTRA.get(p, []))
    exclusions = [(i, 0, ((1 << n)-1) ^ sum(1 << (x-1) for x in holes))
                  for i, holes in enumerate(known)]
    game = Game(k, k, 140, full_rows=p-1, tail_width=4, extra_edges=exclusions)
    expected = embedded(lean_dir, p)
    count = nodes = longest = 0
    for a, b in combinations_with_replacement(range(p), 2):
        layout = structure(p, a, b)
        if any(length >= CUTOFF[p] for _, length, quota in layout if quota == 0):
            continue
        baseline = game.solve(layout)
        actions = baseline
        if p not in (7, 13):
            propagated = solve(game, layout, 80)
            if len(propagated) < len(baseline):
                actions = [list(edge) for edge in propagated]
        if actions != expected.pop((a, b)):
            raise ValueError(f"Proof differs for p={p}, surplus pair {(a, b)}")
        count += 1
        nodes += len(actions)
        longest = max(longest, len(actions))
    if expected:
        raise ValueError("Embedded placements remain unaccounted for")
    print(f"p={p}: regenerated {count} certificates, {nodes} actions, longest {longest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primes", type=int, nargs="+", choices=CUTOFF, default=list(CUTOFF))
    parser.add_argument("--lean-dir", type=Path, default=ROOT / "lean")
    args = parser.parse_args()
    for prime in args.primes:
        check(prime, args.lean_dir)
