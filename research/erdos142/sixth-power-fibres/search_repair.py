"""Search exact residual hypergraphs of the two-digit construction, with a prescribed interval."""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import random

from ortools.sat.python import cp_model

N = 101**2
FIELD = (1 << N)-1
INV = {k: pow(k, -1, N) for k in (1, 2, 3)}


def points(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word ^= bit


def right(word, shift):
    shift %= N
    return (word >> shift) | ((word << (N-shift)) & FIELD)


def verify(S):
    for a in S:
        for b in S:
            if a != b and (2*b-a) % N in S and (3*b-2*a) % N in S:
                raise ValueError(f"progression beginning at {a}, {b}")


class Neighborhood:
    def __init__(self, S, width):
        self.S = S
        self.width = width
        self.sites = sorted(S)
        self.index = {s: j for j, s in enumerate(self.sites)}
        self.marks = {s: 1 << j for s, j in self.index.items()}
        self.blockers = {x: [] for x in range(width) if x not in S}
        word = sum(1 << x for x in S)
        for d in range(1, N//2+1):
            a, b, c = (right(word, n*d) for n in (1, 2, 3))
            left, far = word & a, b & c
            for j, starts in enumerate((a & far, word & far, left & c, left & b)):
                for start in points(starts):
                    x = (start+j*d) % N
                    if x >= width:
                        continue
                    block = sum(self.marks[(start+i*d) % N] for i in range(4) if i != j)
                    self.blockers[x].append(block)
        self.weak = sorted(self.blockers, key=lambda x: len(self.blockers[x]))
        self.fibres = []
        for kind in (lambda x: x % 101, lambda x: x // 101):
            rows = defaultdict(list)
            for x in self.sites:
                rows[kind(x)].append(x)
            self.fibres.extend(rows[k] for k in sorted(rows) if len(rows[k]) >= 4)

    def deletion(self, rng, turn):
        if turn < len(self.fibres):
            return set(self.fibres[turn])
        if turn % 5 == 0:
            a, b = rng.sample(self.fibres, 2)
            return set(a) | set(b)
        seed = rng.choice(self.weak[:rng.randrange(20, 170)])
        ids = set()
        for block in self.blockers[seed]:
            ids.update(points(block))
        size = rng.randrange(12, 45)
        if turn % 4 == 1 and ids:
            row = rng.choice([self.sites[j] % 101 for j in ids])
            ids.update(j for j, x in enumerate(self.sites) if x % 101 == row)
        choices = self.weak[:240]
        rng.shuffle(choices)
        for x in choices:
            if len(ids) >= size:
                break
            covered = {i for b in self.blockers[x] for i in points(b)}
            if not covered or ids.isdisjoint(covered) and rng.random() > .09:
                continue
            ids.update(covered)
        return {self.sites[j] for j in ids}

    def constraints(self, removed, possible):
        deletion_mask = sum(self.marks[x] for x in removed)
        domain = self.S | possible
        variables = removed | possible
        clauses = set()
        for x in possible:
            for edge in self.blockers[x]:
                clauses.add(tuple(sorted([x, *(self.sites[j] for j in points(edge & deletion_mask))])))
        for x, y in combinations(sorted(possible), 2):
            for i, j in combinations(range(4), 2):
                d = (y-x)*INV[j-i] % N
                for a, step in (((x-i*d) % N, d), ((y+i*d) % N, -d)):
                    edge = tuple((a+k*step) % N for k in range(4))
                    if all(p in domain for p in edge):
                        clauses.add(tuple(sorted(p for p in edge if p in variables)))
        return clauses

    def solve(self, removed, rng, seconds, plateau):
        deletion_mask = sum(self.marks[x] for x in removed)
        possible = {x for x, blocks in self.blockers.items()
                    if all(edge & deletion_mask for edge in blocks)}
        if not possible or (len(possible) == 1 and not plateau and self.blockers[next(iter(possible))]):
            return None
        constraints = self.constraints(removed, possible)
        model = cp_model.CpModel()
        take = {x: model.new_bool_var(str(x)) for x in sorted(removed | possible)}
        for edge in sorted(constraints):
            model.add_bool_or(~take[x] for x in edge)
        total = sum(take.values())
        model.add(total >= len(removed) + (0 if plateau else 1))
        model.add(sum(take[x] for x in possible) >= 1)
        model.maximize(total)
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 1
        solver.parameters.random_seed = rng.randrange(1, 2**30)
        solver.parameters.max_time_in_seconds = seconds
        status = solver.solve(model)
        if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
            return None
        return (self.S-removed) | {x for x in take if solver.value(take[x])}


def save(path, S):
    verify(S)
    tmp = path.with_name(path.name+".partial")
    tmp.write_text(" ".join(map(str, sorted(S)))+"\n")
    tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--width", type=int, default=7651)
    parser.add_argument("--seed", type=int, default=142)
    parser.add_argument("--rounds", type=int, default=900)
    parser.add_argument("--seconds", type=float, default=.5)
    args = parser.parse_args()
    S = set(map(int, args.input.read_text().split()))
    if not S or min(S)<0 or max(S)>=args.width or args.width>N:
        raise ValueError("invalid interval")
    rng = random.Random(args.seed)
    best = S
    save(args.output, S)
    local = Neighborhood(S, args.width)
    rng.shuffle(local.fibres)
    offset = 0
    since_best = 0
    print(f"Searching {len(S)} points in width {args.width}, with {len(local.fibres)} structural neighbourhoods.", flush=True)
    for turn in range(args.rounds):
        plateau = since_best > 24 and rng.random() < .12
        removed = local.deletion(rng, turn-offset)
        candidate = local.solve(removed, rng, args.seconds, plateau)
        since_best += 1
        if candidate is not None:
            if len(candidate) > len(best):
                best = candidate
                save(args.output, best)
                print(f"Round {turn} verified {len(best)} points, replacing {len(removed)} old sites.", flush=True)
                since_best = 0
            S = candidate
            local = Neighborhood(S, args.width)
            rng.shuffle(local.fibres)
            offset = turn+1 if since_best == 0 else turn+1-len(local.fibres)
        if turn % 40 == 0:
            print(f"Round {turn}, best {len(best)}, current {len(S)}.", flush=True)
    print(f"Completed {args.rounds} neighbourhoods. Best size {len(best)}.", flush=True)


if __name__ == "__main__":
    main()
