"""Locally extend an explicit period-9777 construction; guesses never certify an upper bound."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random

from EncontraVarios import M, P, difficulty, solve, support, verify


def missing_counts(points):
    """Count endpoint and interior obstructions with the other three sites already present."""
    totals = Counter()
    for a in points:
        for b in points:
            if a == b:
                continue
            c, d = (2*b-a) % M, (3*b-2*a) % M
            if c in points:
                totals[d] += 1
            if d in points:
                totals[c] += 1
    return totals


def candidates(coset, required, old, cost, rng, noise):
    D = support(coset)
    pinned = {r: t % 3 for t in required for r in difficulty(coset, t % P)[0]}
    ranking = []
    for x in range(P):
        if x in D:
            continue
        ends, triples = difficulty(coset, x)
        for v in (x, x+P, x+2*P):
            c = v % 3
            if v in old or any(r in pinned and pinned[r] != c for r in ends):
                continue
            def col(r):
                return c if r in ends else pinned.get(r)
            for a,b,z in triples:
                left, mid, right = col(a), col(b), col(z)
                colours = [h for h in (left, None if mid is None else (2*c-mid)%3, right) if h is not None]
                if len(set(colours)) != len(colours):
                    break
            else:
                ranking.append((cost[v] + noise*rng.random(), v))
    return [v for _,v in sorted(ranking)]


def search(incumbent, output, rounds, pool_size, seconds, seed):
    rng = random.Random(seed)
    best = json.loads(incumbent.read_text())
    verify(best["points"])
    for i in range(rounds):
        coset = best["coset"]
        points = {(x + best["start"]) % M for x in best["points"]}
        old = set(best["extra"])
        assert {v for v in points if v % P not in support(coset)} == old
        keep = (len(old), max(2, len(old)-2), max(2, 2*len(old)//3))[i%3]
        required = set(rng.sample(sorted(old), keep))
        noise = (12, 35, 45, 65)[i%4]
        ranking = candidates(coset, required, old, missing_counts(points), rng, noise)
        pool = sorted(old) + ranking[:pool_size]
        if len(pool) == len(old):
            continue
        row = solve(coset, 0, M, pool, seconds, rng.randrange(2**29), required, points)
        if row is None:
            print(i, "no solver witness in time", flush=True)
            continue
        print(i, len(required), len(ranking), len(pool), row["size"], row["width"], flush=True)
        if (row["size"], -row["width"]) > (best["size"], -best["width"]):
            verify(row["points"])
            best = row
            temp = output.with_suffix(".tmp")
            temp.write_text(json.dumps(row, separators=(",", ":")) + "\n")
            temp.replace(output)
    print("best", best["size"], best["width"], flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("incumbent", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--rounds", type=int, default=12)
    cli.add_argument("--pool", type=int, default=55)
    cli.add_argument("--seconds", type=float, default=4)
    cli.add_argument("--seed", type=int, default=1090)
    args = cli.parse_args()
    search(args.incumbent, args.output, args.rounds, args.pool, args.seconds, args.seed)
