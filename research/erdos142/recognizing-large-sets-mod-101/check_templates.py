"""Direct check of the affine clues, their pair incidences and the 34 recorded completions."""
from collections import Counter
import json
from pathlib import Path

P = 101
FIELD = (1 << P) - 1
ROOT = Path(__file__).resolve().parent


def sites(word):
    return [x for x in range(P) if word >> x & 1]


def translate(word, shift):
    return ((word << shift) & FIELD) | (word >> (P - shift))


def scaled(word, multiplier):
    return sum(1 << ((multiplier*x) % P) for x in sites(word))


def free(word):
    return all(not (word & translate(word, d) & translate(word, 2*d % P)
                    & translate(word, 3*d % P)) for d in range(1, P))


def main():
    seeds, quartics = json.loads((ROOT/"roots.json").read_text())
    assert [r["key"] for r in seeds["roots"]] == list(range(16))
    placements = {}
    solutions = set()
    reps = []
    for row in seeds["roots"]:
        seed = int(row["core"], 16)
        target, = (int(w, 16) for w in row["solutions"])
        assert free(target) and target.bit_count() == 31
        assert seed.bit_count() == 11 and seed & target == seed
        reps.append(target)
        for u in range(1, P):
            first, second = scaled(seed, u), scaled(target, u)
            for v in range(P):
                clue, solution = translate(first, v), translate(second, v)
                assert clue not in placements and solution not in solutions
                placements[clue] = solution
                solutions.add(solution)
    for target in reps:
        identified = [owner for clue, owner in placements.items() if clue & target == clue]
        assert identified == [target]
    # Translation invariance takes any prescribed point to zero.
    through_zero = [word for word in placements if word & 1]
    counts = Counter(x for word in through_zero for x in sites(word) if x != 0)
    assert len(through_zero) == 17600 and counts == dict.fromkeys(range(1, P), 1760)
    quarter = [pow(16, j, P) for j in range(25)]
    words = set()
    for row in quartics["roots"]:
        for s in row["solutions"]:
            w = int(s, 16)
            assert w not in words and w in solutions and free(w)
            assert sum(((w >> x) & 1) << j for j, x in enumerate(quarter)) == row["key"]
            words.add(w)
    assert len(placements) == len(solutions) == 161600 and len(words) == 34
    print("161600 distinct clues and targets. Each listed target contains exactly one clue.")
    print("17600 clues through each point and 1760 through each pair of distinct points.")
    print("34 distinct listed configurations on the 13 recorded quartic patterns.")


if __name__ == "__main__":
    main()
