"""Independent verification for four-term progressions modulo 101."""

P = 101
DIGITS = {
    0, 4, 6, 7, 10, 12, 21, 22, 23, 25, 26, 28, 32, 33, 34,
    37, 39, 50, 51, 53, 54, 58, 59, 60, 63, 64, 66, 70, 71, 73, 78,
}

# Interval values supplied by F. A. C. Cariboni, OEIS A003003,
# https://oeis.org/A003003/b003003.txt (terms 1 through 142).
INTERVAL = (0,
    1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10,
    11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18,
    19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24, 24, 24, 25,
    25, 26, 26, 26, 27, 28, 28, 28, 28, 29, 29, 30, 30, 30, 30, 31,
    31, 32, 32, 33, 33, 34, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37,
    37, 38, 38, 39, 39, 39, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42,
    43, 43, 44, 44, 45, 45, 45, 46, 47, 47, 48, 48, 48, 48, 48, 49,
    49, 50, 50, 50, 50, 50, 50, 51, 51, 52, 52, 52, 52, 53, 53, 53,
    54, 54, 54, 55, 55, 56, 56, 56, 56, 57, 57, 57, 58, 58,
)


def deficit(s, m, n):
    """Smallest total product of two upper-bound deficits at these lengths.

    Both windows use the same affine ordering. The expected product of the
    occupancies increases with overlap when 0 < s < 101, so use the minimum
    overlap of the two arcs. Each full period contributes exactly s marks.
    """
    w, v = m % P, n % P
    first = INTERVAL[m] - (m // P) * s
    second = INTERVAL[n] - (n // P) * s
    overlap = max(0, w + v - P)
    pair_total = (w*v - overlap) * s * (s-1) + overlap * (P-1) * s
    return P*(P-1)*first*second - (P-1)*s*(v*first + w*second) + pair_total


def main():
    assert len(DIGITS) == 31 and min(DIGITS) == 0 and max(DIGITS) == 78
    edges = {
        tuple(sorted((a + j * d) % P for j in range(4)))
        for a in range(P) for d in range(1, P)
    }
    assert len(edges) == 5050
    assert all(any(x not in DIGITS for x in edge) for edge in edges)
    assert sum(1 << x for x in DIGITS) == 315321467836602410603729
    print('31 marked residues, span 79, all 5050 modular progressions checked.')

    first = second = mixed = maximum = 0
    for d in range(1, P):
        row = [int((j * d) % P in DIGITS) for j in range(2 * P)]
        prefix = [0]
        for mark in row:
            prefix.append(prefix[-1] + mark)
        for a in range(P):
            x = prefix[a + 39] - prefix[a]
            y = prefix[a + 78] - prefix[a + 39]
            first += x
            second += y
            mixed += x * y
            maximum = max(maximum, len(DIGITS) + x)
    s = len(DIGITS)
    assert first == second == 39 * (P - 1) * s
    assert mixed == 39 * 39 * s * (s - 1)
    print(f'All 10100 affine orders checked. Largest length-140 window in the example: {maximum}.')

    # For a hypothetical 40-set the tabulated interval bound makes X,Y <= 17.
    # The two transitive moments then give a negative sum of nonnegative products.
    s = 40
    mixed_deficit = 10100 * 17**2 - 2 * 17 * 39 * 100 * s + 39**2 * s * (s-1)
    assert mixed_deficit == -12340
    print('At 40 marks and cap 17, the mixed deficit is -12340.')
    assert deficit(40, 140, 140) == -12340
    assert deficit(52, 32, 32) == -2352

    lengths = range(1, len(INTERVAL))
    smallest = min((deficit(39, m, n), m, n) for m in lengths for n in lengths)
    assert smallest == (3782, 1, 1)
    print('At 39 marks, none of the 20164 two-window tests from the table contradicts the cap.')

if __name__ == '__main__':
    main()
