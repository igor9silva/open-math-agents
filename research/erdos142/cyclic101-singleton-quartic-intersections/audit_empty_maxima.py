"""Cross-check every labelled 30-site solution and its 71 possible additions.

Read the receipts of the empty-quartic search, reconstruct the full set of
extensions directly from progression edges, and compare the resulting
31-site solutions with the independent search fixing a singleton.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

P = 101
FULL = (1 << P) - 1
H = {pow(16, i, P) for i in range(25)}
Q = {8 * h % P for h in H}
SOURCE = ['census_empty_maxima.py', 'empty_maxima.cpp', 'color_extensions.cpp', 'necklaces.cpp']


def bits(points):
    return sum(1 << x for x in points)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('words', type=Path)
    parser.add_argument('--record', type=Path)
    args = parser.parse_args()
    folder = args.folder
    census = json.loads((folder / 'maxima30-census.json').read_text())
    parts = json.loads((folder / 'maxima30-parts.json').read_text())
    single = json.loads((folder / 'singleton-census.json').read_text())
    fingerprint = sha256(b''.join((folder / name).read_bytes() for name in SOURCE)).hexdigest()
    lines = [line for line in args.words.read_bytes().splitlines(keepends=True)
             if int(line.split()[0]) >= 10]
    digest = sha256(b''.join(lines)).hexdigest()
    words = [int(line.split()[1]) for line in lines]
    expected = Counter(w % census['parts'] for w in words)
    if (fingerprint != census['fingerprint'] or digest != census['catalogue_sha256']
            or digest != single['catalogue_sha256'] or len(set(words)) != 97741
            or sorted(r['part'] for r in parts) != list(range(census['parts']))):
        raise ValueError('incomplete catalogue, sources, or parts')
    representatives = set()
    for part in parts:
        models = {tuple(s) for s in part['models']}
        if (part['fingerprint'] != fingerprint or part['words'] != expected[part['part']]
                or len(models) != part['count'] or len(models) != len(part['models'])
                or part['occurrences'] < len(models)):
            raise ValueError('inconsistent empty-quartic receipt')
        representatives.update(models)
    if (sorted(representatives) != [tuple(r['points']) for r in census['models']]
            or len(representatives) != census['orbits'] or census['words'] != len(words)
            or census['anchors'] != 3 * len(words)
            or any(sum(p[k] for p in parts) != census[k] for k in ('words','nodes','occurrences'))):
        raise ValueError('wrong census totals')
    edges = {bits({(x+i*d) % P for i in range(4)}) for x in range(P) for d in range(1,P)}
    if len(edges) != 5050 or any(e.bit_count() != 4 for e in edges):
        raise ValueError('incorrect progression geometry')
    labels = set()
    restored = set()
    histogram = Counter()
    quartic = bits(Q)
    for row in census['models']:
        pts = row['points']
        if pts != sorted(set(pts)) or len(pts) != 30 or not all(0 <= x < P for x in pts):
            raise ValueError('invalid representative')
        orbit = {bits({h*x % P for x in pts}) for h in H}
        if (len(orbit) != row['orbit_size'] or min(orbit) != bits(pts)
                or not labels.isdisjoint(orbit)):
            raise ValueError('wrong orbit')
        labels.update(orbit)
        for mask in orbit:
            if mask & quartic:
                raise ValueError('model meets forbidden class')
            good = FULL ^ mask
            for edge in edges:
                missing = edge & ~mask
                if not missing:
                    raise ValueError('progression in an alleged maximum')
                if missing & (missing-1) == 0:
                    good &= ~missing
            if good & ~quartic:
                raise ValueError('found a 31-site set still avoiding the class')
            if mask == bits(pts) and good != bits(row['restorations']):
                raise ValueError('incorrect restorations in source data')
            histogram[good.bit_count()] += 1
            while good:
                add = good & -good
                restored.add(mask | add)
                good ^= add
    reference = {bits({h*x % P for x in row}) for h in H for row in single['fixed8_models']}
    published_hist = {int(k):v for k,v in census['by_number_of_restorations'].items()}
    if (len(labels) != census['labelled'] or dict(histogram) != published_hist
            or restored != reference or len(restored) != single['labelled_with_singleton']):
        raise ValueError('independent searches disagree')
    receipt = {'distinct_progressions':len(edges), 'rotation_orbits':len(representatives),
               'labelled_30_sets':len(labels), 'candidates_per_30_set':P-30,
               'histogram_of_restorations':dict(sorted(histogram.items())),
               'distinct_31_sets_obtained':len(restored)}
    if args.record:
        args.record.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))


if __name__ == '__main__':
    main()

