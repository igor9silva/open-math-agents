"""Check the lower-bound witnesses and count eight-point defining sets in the catalogue."""
from itertools import combinations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
P = 101
FIELD = (1 << P) - 1


def points(word):
    return [x for x in range(P) if word & (1 << x)]


def mask(xs):
    xs = list(xs)
    if len(set(xs)) != len(xs) or any(not 0 <= x < P for x in xs):
        raise ValueError("invalid residue list")
    return sum(1 << x for x in xs)


def witness(row, representatives):
    u, v = row["u"], row["v"]
    if not 1 <= u < P or not 0 <= v < P:
        raise ValueError("invalid affine coordinates")
    actual = mask((u*x + v) % P for x in points(representatives[row["i"]]))
    if actual != int(row["mask"], 16):
        raise ValueError("incorrect affine image")
    return actual


def known_family(representatives):
    family = set()
    edges = {mask((a + j*d) % P for j in range(4)) for a in range(P) for d in range(1, P)}
    assert len(edges) == 5050
    for representative in representatives:
        assert representative.bit_count() == 31 and all(e & ~representative for e in edges)
        sites = points(representative)
        for u in range(1, P):
            scaled = mask(u*x % P for x in sites)
            for v in range(P):
                family.add(((scaled << v) & FIELD) | (scaled >> (P-v)))
    assert len(family) == 161600
    return family


def check(index, row, representatives, family, expected_count):
    target = representatives[index]
    assert target == int(row["representative"], 16)
    mandatory = mask(row["mandatory"])
    rest = row["outside_mandatory"]
    assert mandatory.bit_count() == 4 and mask(rest) == target & ~mandatory and len(rest) == 27
    assert {int(x) for x in row["one_deletion_neighbors"]} == set(points(mandatory))
    for key, data in row["one_deletion_neighbors"].items():
        other = witness(data, representatives)
        assert other in family and target & ~other == 1 << int(key)

    triples = set()
    for data in row["triple_cover"]:
        other = witness(data, representatives)
        assert other in family and other != target and not mandatory & ~other
        triples.update(combinations(points(other & target & ~mandatory), 3))
    assert len(triples) == row["number_of_triples"] == 2925
    assert triples == set(combinations(sorted(rest), 3))
    eight = mask(row["eight"])
    assert eight.bit_count() == 8 and {a for a in family if not eight & ~a} == {target}

    # Any defining subset must include each mandatory residue. Enumerate the
    # possible four extra sites, removing every choice covered by a rival.
    unique = set(combinations(sorted(rest), 4))
    assert len(unique) == 17550
    traces = {a & target & ~mandatory for a in family if a != target and not mandatory & ~a}
    for overlap in traces:
        unique.difference_update(combinations(points(overlap), 4))
    assert tuple(points(eight & ~mandatory)) in unique and len(unique) == expected_count
    print(f"For class {index}, {len(row['triple_cover'])} witnesses cover {len(triples)} triples. "
          f"Exactly {len(unique)} eight-point sets determine the target within the catalogue.")


def main():
    if not __debug__:
        raise RuntimeError("run without Python's -O option")
    representatives = [int(x, 0) for x in json.loads((ROOT / "representatives.json").read_text())]
    assert len(representatives) == 16
    rows = json.loads((ROOT / "defining_sets.json").read_text())
    assert set(rows) == {"5", "7"}
    family = known_family(representatives)
    for index, count in [(5, 316), (7, 137)]:
        check(index, rows[str(index)], representatives, family, count)


if __name__ == "__main__":
    main()
