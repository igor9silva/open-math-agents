"""Compare affine score tests on the same three previously enumerated search trees."""
import argparse
from itertools import combinations
import json
from pathlib import Path


FIELD = (1 << 101) - 1
H = [pow(16, i, 101) for i in range(25)]
Q = {i * i % 101 for i in range(1, 101)}
TARGET = 31


def mask(sites):
    return sum(1 << x for x in sites)


def sites(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def leaves(tree):
    return 1 if isinstance(tree[0], str) else leaves(tree[1]) + leaves(tree[2])


def all_frames():
    # Inverse images of Q and H. Four multiplier cosets suffice because H stabilizes both.
    frames = []
    for u in (1, 2, 4, 8):
        inv = pow(u, -1, 101)
        for v in range(101):
            q = mask({inv * (x - v) % 101 for x in Q})
            h = mask({inv * (x - v) % 101 for x in H})
            frames.append((u, v, q, h))
    return frames


FRAMES = all_frames()
QMASK = mask(Q)
HMASK = mask(H)
COMPLETES = [{} for _ in range(101)]
PROGRESSIONS = []
for start in range(101):
    for d in range(1, 51):
        ap = tuple((start + i*d) % 101 for i in range(4))
        PROGRESSIONS.append(mask(ap))
        for omitted in range(4):
            triple = sorted(ap[:omitted] + ap[omitted+1:])
            for j, site in enumerate(triple):
                pair = tuple(triple[:j] + triple[j+1:])
                table = COMPLETES[site]
                table[pair] = table.get(pair, 0) | 1 << ap[omitted]


def run(word, tree, use_capacity):
    present = mask([x for i, x in enumerate(H) if word >> i & 1])
    possible = (FIELD ^ HMASK) | present
    for ap in PROGRESSIONS:
        missing = ap & ~present
        if missing.bit_count() == 1:
            possible &= ~missing
    result = {"original_leaves": leaves(tree), "affine_cuts": 0, "trivial_cuts": 0,
              "unchanged_leaves": 0, "example": None}

    def visit(node, chosen, available):
        if isinstance(node[0], str):
            result["unchanged_leaves"] += 1
            return
        h = word.bit_count()
        cap_q = min(2*h, (QMASK & available).bit_count(),
                    TARGET - (chosen & ~QMASK).bit_count())
        if available.bit_count() < TARGET or cap_q < 18:
            result["trivial_cuts"] += 1
            return
        ceiling = 26 * cap_q + h
        witness = None
        for u, v, q, quarter in FRAMES:
            certain_q = (chosen & q).bit_count()
            certain_h = (chosen & quarter).bit_count()
            if use_capacity:
                certain_q = max(certain_q, TARGET - (available & ~q).bit_count())
                certain_h = max(certain_h, TARGET - (available & ~quarter).bit_count())
            score = 26 * certain_q + certain_h
            if score > ceiling:
                witness = (u, v, score)
                break
        if witness:
            result["affine_cuts"] += 1
            if use_capacity and result["example"] is None:
                previous = max(26*(chosen & q).bit_count() + (chosen & quarter).bit_count()
                               for _, _, q, quarter in FRAMES)
                if previous <= ceiling and leaves(node) >= 3:
                    u, v, score = witness
                    result["example"] = dict(word=word, present=list(sites(chosen)),
                                             available=list(sites(available)), u=u, v=v,
                                             older_lower=previous, lower=score,
                                             upper=ceiling, original_leaves=leaves(node))
            return
        x, yes, no = node
        assert available & (1 << x) and not chosen & (1 << x)
        blocked = 0
        for pair in combinations(sites(chosen), 2):
            blocked |= COMPLETES[x].get(pair, 0)
        visit(yes, chosen | (1 << x), available & ~blocked)
        visit(no, chosen, available & ~(1 << x))

    visit(tree, present, possible)
    result["retained_leaves"] = sum(result[k] for k in ("affine_cuts", "trivial_cuts", "unchanged_leaves"))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forest", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    rows = []
    for line in args.forest.open():
        word, tree = json.loads(line)
        row = dict(word=word, present_only=run(word, tree, False), two_sided=run(word, tree, True))
        rows.append(row)
        args.report.write_text(json.dumps(rows, indent=2) + "\n")
        print(word, row["present_only"]["original_leaves"], row["present_only"]["retained_leaves"],
              row["two_sided"]["retained_leaves"], flush=True)


if __name__ == "__main__":
    main()
