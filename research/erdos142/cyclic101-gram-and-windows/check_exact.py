"""Check the integer certificate for the cyclic four-term upper bound 43.

Run with ordinary Python 3. No optimizer, floating-point arithmetic, or
third-party packages are used. All orbit keys are sets of field elements.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import json

P = 101


@cache
def canonical_normalized(points):
    """Lexicographically least affine image containing 0 and 1."""
    return min(tuple(sorted(((x-a)*pow((b-a) % P, -1, P)) % P for x in points))
               for a, b in permutations(points, 2))


def shape(points):
    pts = tuple(sorted({x % P for x in points}))
    if len(pts) < 2:
        return (0,) if pts else ()
    a, b = pts[:2]
    q = pow((b-a) % P, -1, P)
    normal = tuple(sorted((q*(x-a)) % P for x in pts))
    return canonical_normalized(normal)


def check(data):
    if data["prime"] != P or data["excluded_size"] != 44:
        raise ValueError("wrong cyclic group or target size")
    m = data["excluded_size"]
    u = data["kernel"]
    L = data["gram_factor"]
    e = data["equalities"]
    if len(u) != P or len(L) != 50 or not all(len(row) == 50 for row in L):
        raise ValueError("wrong square or kernel dimensions")
    if not all(type(x) is int for seq in [u, e, *L] for x in seq):
        raise ValueError("nonintegral certificate")
    C = [sum(x*y for x,y in zip(u, u[d:]+u[:d])) for d in range(P)]
    # The full ordered double sum avoids the generator's triangular indexing.
    coeff = Counter()
    for a, row in enumerate(L, 1):
        for b, row2 in enumerate(L, 1):
            g = sum(x*y for x,y in zip(row, row2))
            for d, corr in enumerate(C):
                coeff[shape((-a, a, d-b, d+b))] += g*corr
    # At a fixed cardinality, sum of one-point extensions of S equals
    # (m-|S|) times the number of affine copies of S.
    reps = [(), (0,), (0,1), *sorted({shape((0,1,t)) for t in range(2,P)})]
    if len(e) != len(reps)+2:
        raise ValueError("wrong number of equality multipliers")
    coeff[()] -= e[0]
    coeff[shape((0,1,2,3))] -= e[1]
    for s, weight in zip(reps, e[2:]):
        coeff[s] += weight*(m-len(s))
        for z in range(P):
            if z not in s:
                coeff[shape((*s,z))] -= weight
    upper = sum(max(0, a) for a in coeff.values())
    margin = -e[0]-upper
    if (upper, margin) != (data["positive_residual"], data["strict_margin"]) or margin <= 0:
        raise ValueError(f"exact certificate failed with upper={upper}, margin={margin}")
    return coeff, upper, margin


if __name__ == "__main__":
    data=json.loads(Path(__file__).with_name("certificado-44.json").read_text())
    coeff, upper, margin=check(data)
    print("Shapes:",len(coeff))
    print("Positive residual sum:",upper)
    print("Lower bound forced by a 44-set:",-data["equalities"][0])
    print("Strict contradiction margin:",margin)
