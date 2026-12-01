"""Independently enumerate the step menus normalized at their least entry."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

factors = {1, 2, 3, 4, 6, 8}
ratios = sorted({Fraction(u, v) for u in factors for v in factors if u >= v})
denominator = lcm(*(r.denominator for r in ratios))
candidates = [int(denominator * r) for r in ratios]
assert candidates == [6, 8, 9, 12, 16, 18, 24, 36, 48]

def common(steps):
    return set.intersection(*({u*s for u in factors} for s in steps))

primitive = set()
tested = 0
for size in range(1, len(candidates) + 1):
    for tail in combinations(candidates[1:], size - 1):
        steps = (candidates[0], *tail)
        tested += 1
        if common(steps):
            continue
        if any(not common(pair) for pair in combinations(steps, 2)):
            continue
        witnesses = [triple for triple in combinations(steps, 3)
                     if triple[0] == candidates[0] and not common(triple)]
        assert witnesses, steps
        for triple in witnesses:
            primitive.add(tuple(s // gcd(*triple) for s in triple))
assert primitive == {(2,3,8),(1,3,4),(1,3,8),(1,4,6),(1,6,8)}
assert all(not common(p) and all(common(t) for t in combinations(p, 2)) for p in primitive)
print(f"{tested} normalized menus, including every subset containing the least step.")
print("Primitive three-step menus:", sorted(primitive))
print("Forbidden ratios for a distinct ordered pair:", ", ".join(map(str, ratios[1:])))

# A failing menu shares a mark y. For a fixed cap H every such mark is
# at most 8H. This audit enumerates all menus in each of those fibers.
def failures_at(cap):
    result = set()
    for y in range(1, 8 * cap + 1):
        steps = sorted(y // a for a in factors if y % a == 0 and y // a <= cap)
        for size in range(1, len(steps) + 1):
            result.update(combinations(steps, size))
    return result

largest = failures_at(240)
normalized = {tuple(s // gcd(*menu) for s in menu) for menu in largest}
assert len(normalized) == 46
multiplicities = {m: sum(menu[-1] == m for menu in normalized) for m in {menu[-1] for menu in normalized}}
assert multiplicities == {1:1, 2:1, 3:3, 4:4, 6:7, 8:8, 12:10, 24:12}
for cap in range(241):
    observed = sum(menu[-1] <= cap for menu in largest)
    assert observed == sum(n * (cap // m) for m,n in multiplicities.items())
assert len(failures_at(24)) == 168 and len(largest) == 1680
print("46 primitive nonempty failure shapes; 168 failures at cap 24 and 1680 at cap 240.")
