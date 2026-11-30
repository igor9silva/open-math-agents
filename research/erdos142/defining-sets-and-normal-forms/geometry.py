"""Verify all arithmetic progressions and colors in packed leaf columns."""
FIELD=(1<<101)-1

def check_geometry(n, positive, negative, possible, planes, cap=30, scope=None):
    unit = ((1 << (128 * n)) - 1) // ((1 << 128) - 1)
    all_sites = unit * FIELD
    if scope is None:
        scope = all_sites
    def rotate(w, d):
        d %= 101
        low = unit * ((1 << (101 - d)) - 1)
        return ((w >> d) & low) | ((w << (101 - d)) & (all_sites ^ low))
    rotations = [rotate(positive, d) for d in range(101)]
    bad = 0
    for d in range(1, 51):
        for k in range(4):
            pattern = all_sites
            for i in range(4):
                if i != k:
                    pattern &= rotations[((i - k)*d) % 101]
            bad |= pattern
    assert not possible & ~scope
    assert (scope & ~(negative | possible | bad)) == 0
    colored = 0
    for k in range(cap):
        label = all_sites
        for h, plane in enumerate(planes):
            label &= plane if (k >> h) & 1 else ~plane
        colored |= label
    assert not possible & ~colored
    for r in range(1, 101):
        same = possible & rotate(possible, r)
        for plane in planes:
            same &= ~(plane ^ rotate(plane, r))
        if not same:
            continue
        # Derive each pattern from its two positions in an actual progression.
        pairs = 0
        for i in range(4):
            for j in range(i + 1, 4):
                d = (r * pow(j - i, -1, 101)) % 101
                a, b = [h for h in range(4) if h not in (i, j)]
                pairs |= rotations[(a-i)*d % 101] & rotations[(b-i)*d % 101]
        assert not same & ~pairs
