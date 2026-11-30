"""Exhaust the anchored extension searches outside a single quartic coset modulo 101."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
P = 101
H = [pow(16, k, P) for k in range(25)]
MISSING = {8*x % P for x in H}
COUNTS = {10:47907, 11:33134, 12:13644, 13:2818, 14:232, 15:6}


def checked_points(line, expected):
    marker, size, word, anchor, *digits = line.split()
    pts = set(map(int,digits))
    if marker != 'solution' or not 0 <= int(anchor) < 3 or len(pts) != len(digits) or len(pts) != expected:
        raise ValueError('invalid completion')
    if min(pts)<0 or max(pts)>=P or pts&MISSING:
        raise ValueError('point outside the allowed domain')
    first = sum(1<<i for i,x in enumerate(H) if x*(1<<int(anchor))%P in pts)
    if first!=int(word) or first.bit_count()!=int(size):
        raise ValueError('solution has the wrong anchor')
    for a in pts:
        for b in pts:
            if a!=b and (2*b-a)%P in pts and (3*b-2*a)%P in pts:
                raise ValueError('progression in a completion')
    return sorted(pts)


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('output',type=Path)
    cli.add_argument('--core-dir',type=Path,default=HERE)
    cli.add_argument('--parts',type=int,default=97)
    cli.add_argument('--jobs',type=int,default=2)
    args=cli.parse_args()
    if args.jobs<1 or not 1<=args.parts<=1024:
        cli.error('invalid parallelism or partition count')
    core=args.core_dir.resolve()
    sources=[Path(__file__), HERE/'avoid_quartic.cpp', core/'color_extensions.cpp', core/'necklaces.cpp']
    fingerprint=sha256(b''.join(p.read_bytes() for p in sources)).hexdigest()
    records=args.output.resolve()/(fingerprint[:16]+'-'+str(args.parts))
    records.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(prefix='erdos142-empty-quartic-') as tmp:
        tmp=Path(tmp)
        for binary,source in [('catalogue',core/'necklaces.cpp'),('search',HERE/'avoid_quartic.cpp')]:
            subprocess.run(['c++','-std=c++17','-O3','-I',core,source,'-o',tmp/binary],check=True)
        catalogue=subprocess.run([tmp/'catalogue','list'],capture_output=True,text=True,check=True)
        words=[]
        for line in catalogue.stdout.splitlines():
            n,w=map(int,line.split())
            if n>=10:
                words.append((n,w))
        if Counter(n for n,_ in words)!=COUNTS or len({w for _,w in words})!=len(words):
            raise ValueError('unexpected root catalogue')
        table=tmp/'words.txt'
        table.write_text(''.join(f'{n} {w}\n' for n,w in words))
        digest=sha256(table.read_bytes()).hexdigest()
        control=tmp/'control.txt'
        control.write_text('12 1279737\n')
        pos=subprocess.check_output([tmp/'search',control,'0','1','30'],text=True)
        positive=checked_points(pos.strip(),30)
        by_part=Counter(w%args.parts for _,w in words)
        def check(i):
            target=records/f'part-{i:04}.json'
            if target.exists():
                rec=json.loads(target.read_text())
            else:
                line=subprocess.check_output([tmp/'search',table,str(i),str(args.parts),'31'],text=True).strip()
                if line.startswith('solution '):
                    points=checked_points(line,31)
                    (records/f'counterexample-{i}.json').write_text(json.dumps(points)+'\n')
                    raise ValueError(f'31-point example in part {i}: {points}')
                m=re.fullmatch(r'part (\d+)/(\d+) goal 31 words (\d+) anchors (\d+) nodes (\d+) completions 0',line)
                if not m or list(map(int,m.groups()[:2]))!=[i,args.parts]:
                    raise ValueError(line)
                rec=dict(part=i,words=int(m[3]),anchors=int(m[4]),nodes=int(m[5]),
                         catalogue_sha256=digest,implementation_sha256=fingerprint)
            if (rec['part']!=i or rec['catalogue_sha256']!=digest or rec['implementation_sha256']!=fingerprint
                    or rec['words']!=by_part[i] or rec['anchors']!=3*by_part[i] or rec['nodes']<=0):
                raise ValueError('invalid part receipt')
            pending=target.with_suffix('.tmp')
            pending.write_text(json.dumps(rec,sort_keys=True)+'\n')
            pending.replace(target)
            return rec
        results=[]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            workers=[pool.submit(check,i) for i in range(args.parts)]
            for job in as_completed(workers):
                row=job.result(); results.append(row)
                if len(results)%5==0 or len(results)==args.parts:
                    print(f'{len(results)}/{args.parts} parts, {sum(r["words"] for r in results)} root words',flush=True)
        total=dict(root_words=len(words),anchored_searches=sum(r['anchors'] for r in results),
                   search_nodes=sum(r['nodes'] for r in results),completions=0,
                   implementation_sha256=fingerprint,catalogue_sha256=digest,parts=args.parts,
                   checked_positive_control=positive,root_counts=COUNTS)
        (records/'census.json').write_text(json.dumps(total,indent=2)+'\n')
        print(json.dumps(total),flush=True)


if __name__=='__main__':
    main()
