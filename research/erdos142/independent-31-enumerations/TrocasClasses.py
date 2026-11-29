"""Find every one-point exchange from each supplied affine orbit of 31-sets."""

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

P = 101


def affine_form(points):
    """An invariant with values in the power set, equivariant before normalization."""
    mu = sum(points) * pow(len(points), -1, P) % P
    centered = [(x - mu) % P for x in points]
    second = sum(x * x for x in centered) % P
    third = sum(x**3 for x in centered) % P
    if not second or not third:
        # Cover the remaining inputs using all scalings of the centered set.
        return min(tuple(sorted(u * x % P for x in centered)) for u in range(1, P))
    scale = second * pow(third, -1, P)
    return tuple(sorted(scale * x % P for x in centered))


def edges():
    return {frozenset((a + j * d) % P for j in range(4))
            for a in range(P) for d in range(1, P)}


@dataclass
class Local:
    points: frozenset
    exchanges: Counter
    completions: Counter
    extensions_of_thirty: list
    moves: list
    covers: dict


def analyze(points, incident):
    moves = Counter()
    details = []
    covers = {}
    completions = Counter()
    extensions = [0] * P
    for y in range(P):
        if y in points:
            continue
        blocked = [others for others in incident[y] if others <= points]
        assert blocked, "The supplied set extends to 32"
        completions[len(blocked)] += 1
        allowed = frozenset.intersection(*blocked)
        # Begin with three points. Each extra witness removes at least one
        # until the verified intersection equals the set of allowed deletions.
        blocked.sort(key=lambda triple: tuple(sorted(triple)))
        for k in range(1, 5):
            cover = next((group for group in combinations(blocked, k)
                          if frozenset.intersection(*group) == allowed), None)
            if cover is not None:
                break
        assert cover is not None
        covers[y] = cover
        for x in allowed:
            neighbor = points - {x} | {y}
            assert not any(t <= neighbor for t in incident[y])
            moves[affine_form(neighbor)] += 1
            details.append((x, y, neighbor))
            extensions[x] += 1
    return Local(points, moves, completions, [1 + extensions[x] for x in points],
                 details, covers)


def load_rows(logs):
    reps = set()
    for path in logs:
        for line in path.read_text().splitlines():
            if line.startswith("COUNT "):
                reps.add(tuple(map(int, line.split()[2:])))
    return sorted(reps, key=lambda row: sum(1 << x for x in row))


def affine_map(source, target):
    inv_size = pow(len(source), -1, P)
    source_mean = sum(source) * inv_size % P
    target_mean = sum(target) * inv_size % P
    maps = []
    for u in range(1, P):
        v = (target_mean - u * source_mean) % P
        if {(u*x + v) % P for x in source} == target:
            maps.append((u, v))
    assert len(maps) == 1, "The labeled orbit must have trivial stabilizer"
    return maps[0]


def coordinates(data):
    names = {affine_form(entry.points): i for i, entry in enumerate(data)}
    rows = []
    for entry in data:
        row = []
        for x, y, target in entry.moves:
            j = names[affine_form(target)]
            u, v = affine_map(data[j].points, target)
            row.append((x, y, j, u, v))
        rows.append(sorted(row))
    return rows


def labeled_components(rows):
    unvisited = {(i,u,v) for i in range(len(rows)) for u in range(1,P) for v in range(P)}
    hist = Counter()
    while unvisited:
        root = unvisited.pop()
        stack = [root]
        vertices = 1
        degree_sum = 0
        while stack:
            i, u, v = stack.pop()
            degree_sum += len(rows[i])
            for _, _, j, a, b in rows[i]:
                neighbor = (j, u*a % P, (u*b+v) % P)
                if neighbor in unvisited:
                    unvisited.remove(neighbor)
                    stack.append(neighbor)
                    vertices += 1
        assert degree_sum % 2 == 0
        hist[vertices, degree_sum//2] += 1
    return dict(sorted(hist.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="+", type=Path)
    args = parser.parse_args()
    ordered = load_rows(args.logs)
    keys = [affine_form(a) for a in ordered]
    assert len(set(keys)) == len(keys)
    names = {key: i + 1 for i, key in enumerate(keys)}
    all_edges = edges()
    assert len(all_edges) == 5050
    incident = [[e - {y} for e in all_edges if y in e] for y in range(P)]
    assert all(len(b) == 200 for b in incident)
    data = [analyze(frozenset(a), incident) for a in ordered]
    unknown = {key for entry in data for key in entry.exchanges if key not in names}
    print("additional neighboring classes", len(unknown))
    for key in sorted(unknown):
        print("new centered form", *key)
    for i, entry in enumerate(data):
        row = {names[k]: v for k, v in entry.exchanges.items() if k in names}
        print("class", i + 1, "width", max(entry.points)+1, "neighbors", dict(sorted(row.items())),
              "completions after deletion", dict(sorted(Counter(entry.extensions_of_thirty).items())))
        for j, n in row.items():
            assert n == data[j - 1].exchanges[keys[i]]
    if unknown:
        return
    pending = set(range(len(keys)))
    while pending:
        visited = set()
        stack = [min(pending)]
        while stack:
            i = stack.pop()
            if i in visited:
                continue
            visited.add(i)
            stack.extend(names[k] - 1 for k in data[i].exchanges)
        pending -= visited
        print("component (orbit indices)", *[i + 1 for i in sorted(visited)])
    degrees = Counter(d for entry in data for d in entry.extensions_of_thirty)
    totals = {}
    for d, incidence in sorted(degrees.items()):
        assert 10100 * incidence % d == 0
        totals[d] = 10100 * incidence // d
    print("30-subsets of these orbits by number of 31-completions", totals,
          "total", sum(totals.values()))
    print("labeled components by (vertex count, edge count)", labeled_components(coordinates(data)))
    print("minimum blocker counts per outside point",
          dict(sorted(Counter(len(c) for entry in data for c in entry.covers.values()).items())))


if __name__ == "__main__":
    main()
