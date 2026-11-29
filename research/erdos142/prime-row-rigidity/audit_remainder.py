"""Finite audits of monic division, residue matchings and the numerical cutoff.
Run with Python 3.10+. No third-party modules are required.
"""
from collections import Counter
from itertools import combinations, product
from math import isqrt, lcm


def site_poly(sites):
    result = [1]
    for x in sites:
        nxt = [0] * (len(result) + 1)
        for i, a in enumerate(result):
            nxt[i] -= x*a
            nxt[i+1] += a
        result = nxt
    return result


def divide(dividend, divisor):
    assert divisor[-1] == 1
    values = list(dividend)
    while len(values) >= len(divisor):
        offset = len(values)-len(divisor)
        a = values[-1]
        for i, b in enumerate(divisor):
            values[offset+i] -= a*b
        assert values.pop() == 0
    while values and values[-1] == 0:
        values.pop()
    return values


def value(poly, x):
    total = 0
    for a in reversed(poly):
        total = total*x+a
    return total


def polynomial_audit():
    checked = 0
    for word in product(range(3), repeat=8):
        xs = [i+1 for i, label in enumerate(word) if label == 1]
        ys = [i+1 for i, label in enumerate(word) if label == 2]
        if not xs or len(xs) > len(ys):
            continue
        a, b = site_poly(xs), site_poly(ys)
        r = divide(b, a)
        assert r and all(value(r, x) == value(b, x) != 0 for x in xs)
        sign_changes = sum(value(r, x)*value(r, z) < 0 for x,z in zip(xs,xs[1:]))
        assert len(r)-1 >= sign_changes
        n, m = len(ys), len(xs)
        for k, coeff in enumerate(r):
            assert abs(coeff) <= 2**(n-m+1)*(8*max(n,m))**(n-k)
        moduli = [d for d in range(1,9) if Counter(x%d for x in xs) <= Counter(y%d for y in ys)]
        modulus = lcm(*moduli)
        assert all(a % modulus == 0 for a in r)
        checked += 1
    return checked


def grid_audit():
    grids = matchings = groups = 0
    for p, j in ((3, 2), (3, 3), (5, 4)):
        n = p*(p-1)+j
        edges = [sum(1<<(a+i*d) for i in range(p))
                 for d in range(1, (n-1)//(p-1)+1)
                 for a in range(1, n-(p-1)*d+1)]
        for raw in combinations(range(1,n+1),p+j-2):
            mask = sum(1<<x for x in raw)
            if any(mask & edge == 0 for edge in edges):
                continue
            holes = set(raw)
            rows = [sorted(x-i*p for x in holes if i*p < x <= (i+1)*p) for i in range(p-1)]
            assert all(rows)
            for c in range(1,p+1):
                full = [row == [c] for row in rows]
                length = 0
                for i in range(len(full)):
                    k = i
                    while k < len(full) and full[k]:
                        k += 1
                    length = max(length,k-i)
                if not length:
                    continue
                col = {x for x in range(1,n+1) if x%p == c%p}
                xs, ys = sorted(col-holes), sorted(holes-col)
                assert xs and 0 <= len(ys)-len(xs) <= j-1
                for d in range(1,length+1):
                    assert Counter(x%d for x in xs) <= Counter(y%d for y in ys)
                    matched = []
                    for x in xs:
                        z = next(z for z in raw if z in col and z%d == x%d)
                        direction = 1 if x < z else -1
                        run = [x+direction*i*d for i in range(p)]
                        matched.append(next(y for y in run if y in holes))
                    assert set(matched) <= set(ys) and len(set(matched)) == len(xs)
                    matchings += 1
                r = divide(site_poly(ys), site_poly(xs))
                assert r and all(a % lcm(*range(1,length+1)) == 0 for a in r)
                sign_changes = sum(value(r,x)*value(r,z)<0 for x,z in zip(xs,xs[1:]))
                assert sign_changes >= len(xs)-(3*j-2)
                assert len(ys)-(len(r)-1) <= 4*j-3
                groups += 1
            grids += 1
    return grids, matchings, groups


def arithmetic_audit():
    for p in range(1024,50000):
        length = (p-1)//3
        assert length >= 8*(isqrt(p)+5)
        assert length > 28*p.bit_length()+12
    # For k=floor(log2 p), 2^k>84(k+1)+39 is preserved when k increases.
    assert 2**10 > 84*11+39 and 84 <= 2**10


if __name__ == '__main__':
    print('Disjoint finite polynomial pairs checked:', polynomial_audit())
    print('Affordable transversals, residue matchings and sign counts:', grid_audit())
    arithmetic_audit()
    print('Numerical inequalities checked for each integer from 1,024 through 49,999.')
