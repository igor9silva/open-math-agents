"""Enumerate the 30-point maximizers avoiding 8H; verify and classify every reported orbit."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
P=101
H=tuple(pow(16,k,P) for k in range(25))
Q={8*x%P for x in H}
EDGES={frozenset((a+i*d)%P for i in range(4)) for a in range(P) for d in range(1,P)}
CATALOGUE='6833839185380c81166c2136d36e3f643b5f923ebaa8480720f15d5f31d02011'

def bits(points):
    return sum(1<<x for x in points)

def examine(row):
    points=set(row)
    if list(row)!=sorted(points) or len(points)!=30 or not points<=set(range(P))-Q:
        raise ValueError('invalid support or cardinality')
    images={bits(h*x%P for x in points) for h in H}
    if bits(points)!=min(images):raise ValueError('noncanonical orbit')
    possible=set(range(P))-points
    for edge in EDGES:
        missing=edge-points
        if not missing:raise ValueError('contains a four-term progression')
        if len(missing)==1:possible-=missing
    return len(images),sorted(possible)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('words',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--core-dir',type=Path,default=HERE)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--parts',type=int,default=127)
    a=parser.parse_args()
    if not (1<=a.parts<=1024 and a.jobs>=1):parser.error('invalid partition size')
    core=a.core_dir.resolve()
    files=[Path(__file__),HERE/'empty_maxima.cpp',core/'color_extensions.cpp',core/'necklaces.cpp']
    identity=sha256(b''.join(p.read_bytes() for p in files)).hexdigest()
    dest=a.output.resolve()/(identity[:16]+'-'+str(a.parts));dest.mkdir(parents=True,exist_ok=True)
    words=[(n,w) for n,w in (map(int,line.split()) for line in a.words.read_text().splitlines()) if n>=10]
    text=''.join(f'{n} {w}\n' for n,w in words)
    if sha256(text.encode()).hexdigest()!=CATALOGUE:raise ValueError('unexpected starting table')
    counts=Counter(w%a.parts for _,w in words)
    def save(p,data):
        t=p.with_suffix('.tmp');t.write_text(json.dumps(data)+'\n');t.replace(p)
    with TemporaryDirectory(prefix='quartic-maxima-') as tmp:
        tmp=Path(tmp);binary=tmp/'census';source=tmp/'words';source.write_text(text)
        subprocess.run(['c++','-std=c++17','-O3','-I',core,HERE/'empty_maxima.cpp','-o',binary],check=True)
        def run(i):
            path=dest/f'part-{i:04}.json'
            if path.exists():entry=json.loads(path.read_text())
            else:
                lines=subprocess.check_output([binary,source,str(i),str(a.parts)],text=True).splitlines()
                match=re.fullmatch(r'part (\d+)/(\d+) words (\d+) nodes (\d+) occurrences (\d+) orbits (\d+)',lines[-1])
                if not match or list(map(int,match.groups()[:2]))!=[i,a.parts]:raise ValueError('invalid receipt')
                found=[]
                for l in lines[:-1]:
                    tag,*xs=l.split()
                    if tag!='orbit':raise ValueError(l)
                    found.append(list(map(int,xs)))
                entry=dict(part=i,words=int(match[3]),nodes=int(match[4]),occurrences=int(match[5]),
                           count=int(match[6]),models=found,fingerprint=identity)
            if (entry['part']!=i or entry['words']!=counts[i] or entry['fingerprint']!=identity or
                    entry['count']!=len(set(map(tuple,entry['models']))) or entry['count']!=len(entry['models'])
                    or entry['occurrences']<entry['count']):raise ValueError('invalid part')
            for pts in entry['models']:examine(pts)
            save(path,entry);return entry
        parts=[]
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            for job in as_completed([pool.submit(run,i) for i in range(a.parts)]):
                p=job.result();parts.append(p)
                if len(parts)%5==0 or len(parts)==a.parts:
                    print(f"{len(parts)}/{a.parts} parts, {len({tuple(s) for p in parts for s in p['models']})} quartic orbits",flush=True)
    models=sorted({tuple(row) for p in parts for row in p['models']})
    hist=Counter();out=[]
    for row in models:
        size,rest=examine(row);hist[len(rest)]+=size
        if not set(rest)<=Q:raise ValueError('restoration still misses the class')
        out.append(dict(points=list(row),orbit_size=size,restorations=rest))
    result=dict(fingerprint=identity,parts=a.parts,catalogue_sha256=CATALOGUE,words=len(words),anchors=3*len(words),
                nodes=sum(p['nodes'] for p in parts),occurrences=sum(p['occurrences'] for p in parts),
                orbits=len(out),labelled=sum(hist.values()),by_number_of_restorations=dict(sorted(hist.items())),models=out)
    save(dest/'census.json',result)
    print({k:v for k,v in result.items() if k!='models'},flush=True)

if __name__=='__main__':main()
