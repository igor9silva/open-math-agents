"""Collect all 31-site models with a singleton quartic intersection, normalized to 8."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
P=101
H={pow(16,i,P) for i in range(25)}
Q={8*x%P for x in H}
CATALOGUE='6833839185380c81166c2136d36e3f643b5f923ebaa8480720f15d5f31d02011'


def check(model):
    pts=set(model)
    if len(pts)!=31 or list(model)!=sorted(pts) or min(pts)<0 or max(pts)>=P or pts&Q!={8}:
        raise ValueError('incorrect size, normalization or domain')
    for a in pts:
        for b in pts:
            if a!=b and (2*b-a)%P in pts and (3*b-2*a)%P in pts:
                raise ValueError('four-term progression')


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('words',type=Path)
    cli.add_argument('output',type=Path)
    cli.add_argument('--core-dir',type=Path,default=HERE)
    cli.add_argument('--jobs',type=int,default=2)
    cli.add_argument('--parts',type=int,default=193)
    args=cli.parse_args()
    if not 1<=args.parts<=1024 or args.jobs<1:cli.error('invalid worker or partition count')
    core=args.core_dir.resolve()
    sources=[Path(__file__),HERE/'one_quartic.cpp',core/'color_extensions.cpp',core/'necklaces.cpp']
    fingerprint=sha256(b''.join(p.read_bytes() for p in sources)).hexdigest()
    store=args.output.resolve()/(fingerprint[:16]+'-'+str(args.parts))
    store.mkdir(parents=True,exist_ok=True)
    words=[(n,w) for n,w in (map(int,s.split()) for s in args.words.read_text().splitlines()) if n>=10]
    content=''.join(f'{n} {w}\n' for n,w in words)
    if sha256(content.encode()).hexdigest()!=CATALOGUE:raise ValueError('wrong catalogue')
    counts=Counter(w%args.parts for _,w in words)
    with TemporaryDirectory(prefix='single-quartic-') as tmp:
        tmp=Path(tmp)
        roots=tmp/'catalogue.txt';roots.write_text(content)
        binary=tmp/'enumerate'
        subprocess.run(['c++','-O3','-std=c++17','-I',core,HERE/'one_quartic.cpp','-o',binary],check=True)
        def part(i):
            file=store/f'part-{i:04}.json'
            if file.is_file():row=json.loads(file.read_text())
            else:
                data=subprocess.check_output([binary,roots,str(i),str(args.parts)],text=True)
                *rows,last=data.strip().splitlines()
                match=re.fullmatch(r'part (\d+)/(\d+) words (\d+) allowed_single_sites (\d+) nodes (\d+) occurrences (\d+) fixed8_models (\d+)',last)
                if not match or list(map(int,match.groups()[:2]))!=[i,args.parts]:raise ValueError(last)
                found=[]
                for line in rows:
                    label,*xs=line.split()
                    if label!='model':raise ValueError(line)
                    found.append(list(map(int,xs)))
                row=dict(part=i,words=int(match[3]),allowed=int(match[4]),nodes=int(match[5]),
                         occurrences=int(match[6]),number=int(match[7]),models=found,fingerprint=fingerprint)
            if (row['part']!=i or row['words']!=counts[i] or row['number']!=len(row['models'])
                    or row['occurrences']<row['number'] or len({tuple(x) for x in row['models']})!=row['number']
                    or row['fingerprint']!=fingerprint):
                raise ValueError('invalid receipt')
            for model in row['models']:check(model)
            pending=file.with_suffix('.tmp');pending.write_text(json.dumps(row)+'\n');pending.replace(file)
            return row
        rows=[]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for task in as_completed([pool.submit(part,i) for i in range(args.parts)]):
                row=task.result();rows.append(row)
                if len(rows)%5==0 or row['number'] or len(rows)==args.parts:
                    distinct={tuple(x) for r in rows for x in r['models']}
                    print(f"{len(rows)}/{args.parts} parts, {sum(r['words'] for r in rows)} words, "
                          f"{len(distinct)} fixed-8 models",flush=True)
    unique=sorted({tuple(x) for r in rows for x in r['models']})
    all_labelled={tuple(sorted(h*x%P for x in s)) for s in unique for h in H}
    if len(all_labelled)!=25*len(unique):raise ValueError('singleton stabilizer mismatch')
    result=dict(fingerprint=fingerprint,catalogue_sha256=CATALOGUE,parts=args.parts,words=len(words),
                nodes=sum(r['nodes'] for r in rows),allowed_single_sites=sum(r['allowed'] for r in rows),
                occurrences=sum(r['occurrences'] for r in rows),fixed8_models=unique,
                labelled_with_singleton=len(all_labelled))
    (store/'census.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':
    main()
