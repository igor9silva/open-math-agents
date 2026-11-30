"""List every normalized quartic starting word reached by the sixteen 31-sets."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re


P = 101
QUARTER = [pow(16, j, P) for j in range(25)]
HALF = sum(1 << x for x in {n*n % P for n in range(1,P)})


def representatives(path):
    source = path.read_text()
    match = re.search(r'def masks\s*:\s*List ℕ\s*:=\s*\[([^\]]+)\]', source)
    if not match:
        raise ValueError('missing list of representative masks')
    masks = [int(s.strip()) for s in match[1].split(',')]
    if len(masks) != 16 or any(w.bit_count() != 31 or w >> P for w in masks):
        raise ValueError('invalid representatives')
    return masks


def rotations_minimal(w):
    digits = [(w >> i) & 1 for i in range(25)]
    return all(w <= sum(digits[(i + shift) % 25] << i for i in range(25))
               for shift in range(1,25))


def digits(w):
    return [x for x in range(P) if w >> x & 1]


def classify(masks):
    known, shortest, images, by_class = defaultdict(list), {}, set(), []
    minimal = {}
    for i, representative in enumerate(masks):
        pts = digits(representative)
        eligible = Counter()
        shortest_class = P + 1
        for u in range(1,P):
            s = sorted(u*x % P for x in pts)
            wrap = s + [x+P for x in s]
            for start in range(len(s)):
                for k in range(1,len(s)+1):
                    width = wrap[start+k-1] - wrap[start] + 1
                    if k == 31:
                        shortest_class = min(width, shortest_class)
                    if k not in shortest or width < shortest[k][0]:
                        word = sum(1 << (x-wrap[start]) for x in wrap[start:start+k])
                        shortest[k] = (width, word)
            for v in range(P):
                points = [(x+v) % P for x in s]
                word = sum(1 << x for x in points)
                if word in images:
                    raise ValueError('two affine parameters give the same placement')
                images.add(word)
                q = (word & HALF).bit_count()
                if q < 18:
                    continue
                h = sum(((word >> x) & 1) << j for j,x in enumerate(QUARTER))
                if h.bit_count() < 9:
                    continue
                if h not in minimal:
                    minimal[h] = rotations_minimal(h)
                if minimal[h]:
                    known[h].append(dict(model=i, multiplier=u, shift=v, mask=str(word),
                                         squares=q, quartics=h.bit_count()))
                    eligible[q] += 1
        by_class.append(dict(model=i, eligible=sum(eligible.values()), squares=dict(eligible),
                             shortest_width=shortest_class))
    if len(images) != 161600 or any(row['eligible']==0 for row in by_class):
        raise ValueError('incomplete affine orbit traversal')
    return dict(models=masks, affine_images=len(images), square_minimum=18,
                quartic_minimum=9, by_class=by_class,
                by_word={str(w):known[w] for w in sorted(known)}), shortest


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('representatives',type=Path)
    p.add_argument('output',type=Path)
    a = p.parse_args()
    data,shortest = classify(representatives(a.representatives))
    a.output.mkdir(exist_ok=True,parents=True)
    by_word = data['by_word']
    (a.output/'affine-placements.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    inputs = ''.join(f'{int(w).bit_count()} {w}\n' for w in by_word)
    (a.output/'positive-roots.txt').write_text(inputs)
    (a.output/'window-witnesses-101.txt').write_text(''.join(f'{width} {word}\n' for width,word in shortest.values()))
    print(len(by_word),'normalized words and',sum(map(len,by_word.values())),'distinct positive leaves.')
    print('Roots by weight',dict(sorted(Counter(int(w).bit_count() for w in by_word).items())))
    print('Sets by size of square intersection',dict(sorted(Counter(
        row['squares'] for group in by_word.values() for row in group).items())))
    print('SHA256 of word list',sha256(inputs.encode()).hexdigest())


if __name__ == '__main__':
    main()
