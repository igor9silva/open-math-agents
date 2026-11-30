"""Check orbit obstructions and all five-layer digit sets with integer arithmetic."""
from collections import Counter
from itertools import product
from math import gcd
import json
from pathlib import Path
import re

P = 3259
PERIOD = 5 * P
HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_pairs():
    data = json.loads((HERE / 'pairs.json').read_text())
    tags = [pow(3, 181*i, P) for i in range(18)]
    multiplicity = Counter(pow(x, 181, P) for x in range(1, P))
    require(set(tags) == set(multiplicity) and set(multiplicity.values()) == {181},
            'incorrect orbit partition')
    words = [0] * 324
    seen = set()
    for i, j, color, start, step in data['pairs']:
        require(0 <= i < 18 and 0 <= j < 18 and (i, j) not in seen, 'invalid pair')
        require(0 <= color < 3 and 0 <= start < P and 0 <= step < P, 'invalid witness')
        seen.add((i, j))
        for k in range(4):
            z, c = (start+k*step) % P, (color+k) % 3
            present = pow(z, 543, P) == 1 if c == 0 else pow(z, 181, P) == tags[i if c == 1 else j]
            require(present, 'missing site in certified progression')
        words[18*i+j] = (color*P+start)*P+step
    available = set(product(range(18), repeat=2)) - seen
    expected = {(i, j) for i in (0, 6, 12) for j in (0, 6, 12) if i != j}
    require(available == expected and len(seen) == 318, 'wrong compatibility table')
    source = (HERE/'lean'/'DadosDosPares3259.lean').read_text()
    for name, values in [('labels', tags), ('witnesses', words)]:
        match = re.search(r'def '+name+r'\s*:[^\n]*?:=\s*#\[([0-9,]+)\]', source)
        require(match and list(map(int, match[1].split(','))) == values, 'Lean array '+name)
    # For the six compatible pairs and for the two full layers, every projection lies in
    # the same base. A vertical progression would need a residue common to all three layers.
    base = {0} | {x for x in range(1, P) if pow(x, 543, P) == 1}
    require(len(base) == 544, 'cardinality of sixth powers with zero')
    for a in base:
        for b in base:
            require(a == b or (2*b-a) % P not in base or (3*b-2*a) % P not in base,
                    'progression in the sixth powers')
    for i, j in available:
        left = {x for x in range(1, P) if pow(x, 181, P) == tags[i]}
        right = {x for x in range(1, P) if pow(x, 181, P) == tags[j]}
        require(left <= base and right <= base and not left & right, 'incompatible surviving pair')
    print('318 explicit obstructions, 6 compatible pairs, 544 base residues, two layers of size 1088.')


def check_examples():
    base = {(3*pow(x, 6, P)+400) % P for x in range(P)}
    rows = json.loads((HERE/'windows.json').read_text())
    expected = [(1632, 9724), (1634, 11450), (1646, 13992), (1649, 16138)]
    require([(r['size'], r['width']) for r in rows] == expected, 'missing window')
    for row in rows:
        k, w, points = row['size'], row['width'], row['points']
        present = set(points)
        require(len(present) == k and points == sorted(present) and points[0] == 0
                and points[-1]+1 == w <= PERIOD, 'incorrect interval or size')
        for a in points:
            for b in points:
                if a != b and (2*b-a) % PERIOD in present and (3*b-2*a) % PERIOD in present:
                    raise ValueError(f'progression starting with {a} and {b}')
        u, start = row['multiplier'], row['offset']
        require(gcd(u, PERIOD) == 1, 'noninvertible placement')
        inverse = pow(u, -1, PERIOD)
        originals = {((z+start)*inverse + row['original_start']) % PERIOD for z in points}
        counts = Counter(x % P for x in originals)
        require(all(counts[x] == 3 for x in base), 'wrong number of choices in a base fibre')
        require(sum(n for x, n in counts.items() if x not in base) == k-3*len(base),
                'incorrect number of extra sites')
        source = (HERE/'lean'/(row['module']+'.lean')).read_text()
        word = int(re.search(r'def word : ℕ := (0x[0-9a-f]+)', source)[1], 16)
        require(word == sum(1 << x for x in points), 'Lean digit word differs')
        print(f'{k} digits in [0,{w-1}] modulo {PERIOD}, {k-1632} extra sites.')


if __name__ == '__main__':
    check_pairs()
    check_examples()
