#!/usr/bin/env python3
"""Build the witnesses and check them directly as sets of integers. Python 3.10+."""
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations

STEPS = (1, 3, 4)
SMALL = {0, 1, 3, 4, 6, 7, 8, 11, 17, 19, 20, 22, 23, 25, 32, 35, 36, 38, 39, 42}


def row_pair(s, d):
    return {0, s, 2*s, d, d+s, d+2*s}


def free(A):
    for x, y in combinations(sorted(A), 2):
        h = y-x
        if y+h in A and y+2*h in A:
            return False
    return True


def covered(A, limit):
    result = {}
    for s in STEPS:
        starts = sorted(x for x in A if x+s in A and x+2*s in A)
        for i, x in enumerate(starts):
            end = bisect_right(starts, x+limit, lo=i+1)
            for y in starts[i+1:end]:
                result.setdefault(y-x, (s, x))
    return result


def digits(c):
    for s in STEPS:
        block = row_pair(s, c)
        if all(any((a+j*h) % 31 not in block for j in range(4))
               for a in range(31) for h in range(1, 31)):
            return s, block
    raise AssertionError(c)


def powers_in_binary_field(degree):
    """Find a polynomial for which X cycles through every nonzero field element."""
    top = 1 << degree
    for poly in range(top+1, 2*top, 2):
        powers, seen, x = [], set(), 1
        while x and x not in seen:
            powers.append(x)
            seen.add(x)
            x <<= 1
            if x & top:
                x ^= poly
        if x == 1 and len(powers) == top-1:
            return powers
    raise ArithmeticError(degree)


def singer(k):
    """Trace-zero projective points in the cubic extension of GF(2^k)."""
    q = 2**k
    v = q*q+q+1
    table = powers_in_binary_field(3*k)
    power = lambda e: table[e % len(table)]
    P = {i for i in range(v) if power(i) ^ power(q*i) ^ power(q*q*i) == 0}
    times = Counter((x-y) % v for x in P for y in P if x != y)
    assert len(P) == q+1 and all(times[r] == 1 for r in range(1, v))
    return q, v, P


def host(C):
    width = 31*max(C)+30
    sets = [{31*a+j for a in C for j in digits(c)[1]} for c in range(16)]
    while len(sets) > 1:
        shift = 2*width+1
        sets = [a | {shift+t for t in b} for a,b in zip(sets[::2], sets[1::2])]
        width = 3*width+1
    return sets[0]


def small_search(width):
    """Exact cover by admissible six-point subsets of [0,width]."""
    def free_mask(z):
        return all(not (z & (z>>h) & (z>>(2*h)) & (z>>(3*h))) for h in range(1, width//3+1))
    placements = []
    for d in range(1, 5):
        options = set()
        for s in STEPS:
            pattern = row_pair(s, d)
            if free(pattern):
                mask = sum(1 << j for j in pattern)
                options.update(mask<<x for x in range(width-max(pattern)+1))
        placements.append(options)
    @lru_cache(maxsize=None)
    def visit(z):
        pending = [items for items in placements if not any(z & p == p for p in items)]
        if not pending:
            return True
        extensions = [{z | p for p in items if free_mask(z | p)} for items in pending]
        return any(visit(t) for t in min(extensions, key=len))
    return visit(0)


if __name__ == '__main__':
    print('Steps for residues 0 through 15:', [digits(i)[0] for i in range(16)])
    assert free(SMALL) and set(covered(SMALL, 4)) == set(range(1, 5))
    assert not small_search(41) and small_search(42)
    print('Four displacements: width 41 impossible, width 42 attained.')
    for k in range(1, 5):
        q, v, P = singer(k)
        C = P | {v+x for x in P}
        assert free(C) and all(any(x+d in C for x in C) for d in range(v+1))
        B = host(C)
        Q = 31*v-1
        assert free(B)
        assert len(covered(B, Q)) == Q
        assert len(B) <= 192*(q+1) and max(B) <= 5022*v+2470
        print(f'q={q}, modulus={v}, all distances 1..{Q}, sites={len(B)}, span={max(B)-min(B)}')
