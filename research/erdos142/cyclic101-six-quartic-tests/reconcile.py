"""Reconcile every explicit search leaf with a distinct predicted affine image."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from struct import Struct


HEADER = Struct('<IIIII')


def read_exact(file, n):
    b = file.read(n)
    if len(b) != n:
        raise ValueError('truncated search certificate')
    return b


def reconcile(models, forest):
    expected = {int(w):{int(r['mask']):r for r in rows} for w,rows in models['by_word'].items()}
    if sum(map(len,expected.values())) != sum(map(len,models['by_word'].values())):
        raise ValueError('duplicate predicted image')
    totals = Counter()
    summaries = []
    seen = set()
    hash_all = sha256()
    with forest.open('rb') as f:
        while raw := f.read(HEADER.size):
            tag, w, n, scope, planes = HEADER.unpack(raw)
            if tag != 0x31435041 or not 1<=n<=2000000 or scope>2 or planes>6:
                raise ValueError(f'bad record for {w}')
            if w not in expected or w in seen:
                raise ValueError(f'extra or repeated word {w}')
            seen.add(w)
            tree = read_exact(f,2*n-1)
            block = 16*n
            data = read_exact(f,block * (1+(scope==0)+planes))
            for segment in (raw,tree,data): hash_all.update(segment)
            index = 0
            hits = set()
            offset = block if scope==0 else 0
            for code in tree:
                if code < 254:
                    continue
                if code == 254:
                    pos = offset+16*index
                    mask = int.from_bytes(data[pos:pos+16],'little')
                    if mask in hits or mask not in expected[w]:
                        raise ValueError(f'unexpected or repeated explicit leaf at {w}/{index}')
                    hits.add(mask)
                index += 1
            if hits != set(expected[w]) or index != n:
                raise ValueError(f'missing predicted leaf or wrong terminal count at word {w}')
            summaries.append(dict(word=w,leaves=n,models=len(hits)))
            totals['leaves'] += n
            totals['models'] += len(hits)
    if seen!=set(expected):raise ValueError('incomplete root coverage')
    return dict(roots=len(seen),**totals,forest_sha256=hash_all.hexdigest(),per_word=summaries)


def partition_snapshot(models, directory):
    expected = Counter()
    for w, rows in models['by_word'].items():
        expected[int(w)%1021] += len(rows)
    parts = []
    for path in sorted(directory.glob('part-*.json')):
        r = json.loads(path.read_text())
        if r['divisor']!=1021 or path.name!=f"part-{r['part']:05}.json" or r['recognized']!=expected[r['part']]:
            raise ValueError(f'partition receipt differs from independent affine count at {path.name}')
        parts.append(r)
    return dict(partitions=len(parts),roots=sum(r['words'] for r in parts),
                leaves=sum(r['leaves'] for r in parts),matched_models=sum(r['recognized'] for r in parts),
                complete=len(parts)==1021)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('catalogue',type=Path)
    p.add_argument('forest',type=Path)
    p.add_argument('receipt',type=Path)
    p.add_argument('--partitions',type=Path)
    a=p.parse_args()
    catalogue=json.loads(a.catalogue.read_text())
    receipt=reconcile(catalogue,a.forest)
    if a.partitions:
        receipt['full_search_snapshot']=partition_snapshot(catalogue,a.partitions)
    a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print({k:v for k,v in receipt.items() if k!='per_word'})


if __name__=='__main__':main()
