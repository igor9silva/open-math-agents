"""Check exact costs and counts directly against all relevant windows on a line."""
from itertools import combinations
from math import comb, prod


def minimum(length, centers, size):
    """Scan all subsets, keeping the cheapest prefix for each last-hit distance."""
    ends = {s + size - 1 for s in range(length - size + 1)
            if any(s <= x < s + size for x in centers)}
    # Initially no hole has been selected. A lag of size represents no recent hole.
    states = {size: (0, 1)}
    for x in range(length):
        following = {}
        for lag, (cost, count) in states.items():
            options = [(min(size, lag + 1), cost)]
            if x not in centers:
                options.append((0, cost + 1))
            for new_lag, total in options:
                if new_lag == size and x in ends:
                    continue
                old = following.get(new_lag)
                if old is None or total < old[0]:
                    following[new_lag] = total, count
                elif total == old[0]:
                    following[new_lag] = total, count + old[1]
        states = following
    cost = min(c for c, _ in states.values())
    return cost, sum(n for c, n in states.values() if c == cost)


def brute(length, centers, size):
    candidates = sorted(set(range(length)) - centers)
    windows = [set(range(s, s + size)) for s in range(length - size + 1)
               if any(s <= x < s + size for x in centers)]
    for cost in range(len(candidates) + 1):
        hits = sum(all(not window.isdisjoint(holes) for window in windows)
                   for holes in combinations(candidates, cost))
        if hits:
            return cost, hits
    raise AssertionError((length, centers, size))


def chains(indices):
    lengths = []
    for j in sorted(indices):
        if j - 1 in indices:
            lengths[-1] += 1
        else:
            lengths.append(1)
    return lengths


def main():
    profiles = comparisons = boundaries = 0
    for p in range(2, 14):
        for mask in range(256):
            J = {j for j in range(8) if mask >> j & 1}
            centers = {(j + 1) * p - 1 for j in J}
            length = (max(J, default=-1) + 2) * p - 1
            cost, count = minimum(length, centers, p)
            runs = chains(J)
            assert cost == len(J) + len(runs)
            assert count == prod(comb(p + m - 1, m + 1) for m in runs)
            profiles += 1
            if p <= 5 and mask < 8:
                assert (cost, count) == brute(length, centers, p)
                comparisons += 1
        for m in range(1, 7):
            for left in range(p):
                for right in range(p):
                    centers = {left + j * p for j in range(m)}
                    length = left + (m - 1) * p + right + 1
                    cost, count = minimum(length, centers, p)
                    expected = m - 1 + (left + right >= p - 1) + (left == right == p - 1)
                    assert cost == expected, (p, m, left, right, cost, expected)
                    boundaries += 1
                    if p <= 4 and m <= 2:
                        assert (cost, count) == brute(length, centers, p)
                        comparisons += 1
    print(f"Interior profiles checked: {profiles}")
    print(f"Clipped finite examples checked: {boundaries}")
    print(f"Independent exhaustive subset checks: {comparisons}")
    for J in [{0, 1}, {0, 2}]:
        print(f"p=7, J={sorted(J)}, cost and multiplicity =", minimum((max(J)+2)*7-1,
              {(j+1)*7-1 for j in J}, 7))


if __name__ == "__main__":
    main()
