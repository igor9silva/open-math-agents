"""Rebuild two independent enumerators and check the concentration profile modulo 101."""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def affine_key(points):
    return min(sum(1 << ((x-a)*pow((b-a)%101,-1,101)%101) for x in points)
               for a in points for b in points if a != b)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('q',nargs='*',type=int,help='subset of 22, 23, 24, 25, 26 (default: all)')
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    expected=json.loads((root/'profile.json').read_text())
    targets=args.q or [25,26,24,23,22]
    if any(q not in range(22,27) for q in targets):
        parser.error('each q must lie between 22 and 26')
    squares={x*x%101 for x in range(1,101)}
    progressions={tuple(sorted((a+i*d)%101 for i in range(4)))
                  for a in range(101) for d in range(1,101)}
    assert len(squares)==50 and len(progressions)==5050
    assert sum(set(e)<=squares for e in progressions)==350
    with TemporaryDirectory(prefix='square-profile-') as tmp:
        tmp=Path(tmp)
        for name in ['necklaces','audit_half','color_extensions']:
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(root/(name+'.cpp')),
                            '-o',str(tmp/name)],check=True)
        with (tmp/'quarter.txt').open('w') as out:
            stats=subprocess.run([str(tmp/'necklaces'),'list'],stdout=out,stderr=subprocess.PIPE,
                                 check=True,text=True).stderr
        assert stats.startswith('edge classes 2\n') and stats.rstrip().endswith('15 150 6')
        for q in targets:
            exp=expected[str(q)]
            maximum=exp['capacity']
            command=[str(tmp/'audit_half'),str(q)]
            if maximum is not None:
                command.append(str(maximum))
            direct=subprocess.check_output(command,text=True).splitlines()
            header=re.fullmatch(r'square edges 350 quarter edges 50 required (\d+) prefixes (\d+) seeds (\d+) square-dilation orbits (\d+)',direct[0])
            assert header and list(map(int,header.groups()))==[q,exp['prefixes'],exp['seeds'],exp['seed_orbits']]
            classes=[list(map(int,line.split()[1:])) for line in direct
                     if line.startswith('extension ') and not line.startswith('extension size')]
            assert classes==exp['extremal_orbits']
            if maximum is not None:
                witness=list(map(int,direct[-1].split()[2:]))
                assert witness==exp['witness']
                for points in [witness,*classes]:
                    s=set(points)
                    assert len(s)==maximum and len(s&squares)>=q
                    assert all(not set(e)<=s for e in progressions)
                assert len({affine_key(s) for s in classes})==exp['affine_types']
            direct_hist={}
            direct_caps=[]
            for line in direct:
                row=re.fullmatch(r'(\d+) individual (\d+) exact (\d+) orbits (\d+)',line)
                if row:
                    n,single,count,_=map(int,row.groups())
                    if single: direct_hist[n]=single
                    if count: direct_caps.append(n)
            assert max(direct_caps,default=None)==maximum
            color=subprocess.check_output([str(tmp/'color_extensions'),str(q),str((q+1)//2),
                str(tmp/'quarter.txt'),str(maximum or 29)],text=True).splitlines()
            start=re.fullmatch(r'size (\d+) roots on the larger side, completions (\d+) nodes (\d+)',color[0])
            assert start and int(start[1])==q and int(start[2])==exp['seeds']
            color_hist={int(row[1]):int(row[2]) for line in color
                        if (row:=re.fullmatch(r'(\d+) all (\d+) outside (\d+) colored (\d+)',line)) and int(row[2])}
            assert color_hist==direct_hist
            finish=re.fullmatch(r'verified upper (\d+) additional searches (\d+)',color[-1])
            assert finish and int(finish[1])==(maximum or 29)
            print(f'q={q}, seed orbits={exp["seed_orbits"]}, maximum={maximum}, '
                  f'extremal square-dilation classes={len(classes)}, additional coloring searches={finish[2]}',flush=True)


if __name__=='__main__':
    main()
