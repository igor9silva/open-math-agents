"""Rebuild both independent interval searches and audit all returned witnesses."""
import argparse
from itertools import combinations
from pathlib import Path
import os
import subprocess
import tempfile

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--extended', action='store_true', help='also test the larger Maran 4.2 cases with the ray search')
args=parser.parse_args()

def meets(k,n,holes):
    return all(any(a+i*d in holes for i in range(k))
               for a in range(1,n+1) for d in range(1,(n-a)//(k-1)+1))

def search(binary,k,n,t):
    run=subprocess.run([binary,str(k),str(n),str(t)],text=True,capture_output=True,check=True)
    lines=run.stdout.rstrip().splitlines()
    status=lines[-1].split()[0]
    assert status in {'exhausted','found'}, lines
    if status=='found':
        assert len(lines)==2 and lines[0].startswith('witness ')
        items=list(map(int,lines[0].split()[1:]))
        assert items==sorted(set(items)) and len(items)<=t
        assert all(1<=x<=n for x in items) and meets(k,n,set(items))
    else:
        assert len(lines)==1
    return status=='found'

with tempfile.TemporaryDirectory(prefix='mixed-progressions-') as tmp:
    binaries=[]
    for src in ['row_search','ray_search']:
        exe=Path(tmp)/src
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(root/(src+'.cpp')),'-o',str(exe)],check=True)
        binaries.append(exe)
    for k in range(3,6):
        for n in range(k,12):
            for t in range(min(n,4)+1):
                direct=any(meets(k,n,set(s)) for s in combinations(range(1,n+1),t))
                assert all(search(exe,k,n,t)==direct for exe in binaries), (k,n,t)
    print('Both programs agree with direct subset enumeration on all small test inputs.',flush=True)
    for p,F in [(3,9),(5,24),(7,46),(11,115),(13,161)]:
        b=(p-1)**2
        for exe in binaries:
            assert not search(exe,p,F-1,(F-1)-(b+1)), (exe,p,'before')
            assert search(exe,p,F,F-(b+1)), (exe,p,'after')
        print(f'p = {p}: F = {F}, last interval attaining the size {b} is {F-1}.',flush=True)
    if args.extended:
        for p in [17,19,23,29]:
            n=p*(p-1)+3
            assert not search(binaries[1],p,n,p+1)
            print(f'Conjecture 4.2 at p = {p}: ray search exhausted [1,{n}] with {p+1} holes.',flush=True)
