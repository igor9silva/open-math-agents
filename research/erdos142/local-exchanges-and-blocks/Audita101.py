"""Check every anchored six-pair core and three positive controls independently.

Usage: python3 Audita101.py ./extensoes101
The coverage check tests missing masks directly for progressions in three
periodic copies. It reads the exact list of roots used by the C++ search.
"""
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import sys

P = 101
FULL = (1 << P) - 1
PAIRS = [0] + [(1 << r) | (1 << (P-r)) for r in range(1, 51)]


def contains_progression(bits):
    # A slope and its negative give the same sets in reverse order.
    word = bits | (bits << P) | (bits << (2*P))
    for step in range(1, 51):
        adjacent = word & (word >> step)
        if adjacent & (adjacent >> (2*step)) & FULL:
            return True
    return False


def anchored_images(radii):
    for unit in radii:
        scale = pow(unit, -1, P)
        image = [r * scale % P for r in radii]
        yield sum(1 << min(x, P-x) for x in image)


def check_cores(executable):
    output = subprocess.check_output([executable, '--list-six'])
    roots = [int(row) for row in output.splitlines()]
    if len(set(roots)) != len(roots):
        raise ValueError('Repeated root')
    covered = set()
    for root in roots:
        radii = [r for r in range(1, 51) if root >> r & 1]
        if len(radii) != 6 or 1 not in radii or root != sum(1 << r for r in radii):
            raise ValueError(f'Invalid root {root}')
        if contains_progression(sum(PAIRS[r] for r in radii)):
            raise ValueError(f'Forbidden progression in root {root}')
        images = set(anchored_images(radii))
        if root != min(images) or not covered.isdisjoint(images):
            raise ValueError(f'Repeated or noncanonical affine class at {root}')
        covered.update(images)
    rejected = 0
    for tail in combinations(range(2, 51), 5):
        root = 2 + sum(1 << r for r in tail)
        if root in covered:
            continue
        bits = PAIRS[1] + sum(PAIRS[r] for r in tail)
        if not contains_progression(bits):
            raise ValueError(f'Uncovered admissible root {tail}')
        rejected += 1
    if len(covered) + rejected != comb(49, 5):
        raise ValueError('Incomplete partition')
    print('canonical', len(roots), 'admissible anchored', len(covered),
          'directly rejected', rejected, 'total', comb(49, 5), flush=True)
    print('ordered root list SHA-256', sha256(output).hexdigest(), flush=True)


def check_controls(executable):
    for size, pairs, index in [(31, 8, 930540), (30, 7, 100005), (28, 6, 23249)]:
        args = [executable, str(size), str(pairs), 'max', '1', str(index), str(index+1)]
        output = subprocess.check_output(args, text=True)
        rows = [s.split()[1:] for s in output.splitlines() if s.startswith('WITNESS ')]
        if len(rows) != 1 or 'TARGET size' not in output:
            raise ValueError(f'Missing control at root {index}')
        points = set(map(int, rows[0]))
        if len(points) != size or any(x < 0 or x >= P for x in points):
            raise ValueError('Invalid control coordinates')
        for start in range(P):
            for step in range(1, P):
                if all((start + j*step) % P in points for j in range(4)):
                    raise ValueError('Progression in control')
        counts = [0] * P
        for x, y in combinations(points, 2):
            counts[(x+y) % P] += 1
        if max(counts) != pairs:
            raise ValueError('Wrong maximum number of opposite pairs')
        print('positive control', size, 'max pairs', pairs, 'root', index,
              'all 10100 ordered progressions checked', flush=True)


if __name__ == '__main__':
    program = str(Path(sys.argv[1]).resolve())
    check_cores(program)
    check_controls(program)
