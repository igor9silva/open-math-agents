"""Check the quarter-core capacity profile and compare optimal extensions to the affine atlas."""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

P=101
powers=[pow(16,i,P) for i in range(25)]
hbits=sum(1<<x for x in powers)
progressions={sum(1<<((a+i*d)%P) for i in range(4)) for a in range(P) for d in range(1,P)}
assert len(progressions)==5050
def mask(xs): return sum(1<<x for x in xs)
def points(word): return [x for x in range(word.bit_length()) if (word>>x)&1]
def word_of(s): return sum(1<<i for i,x in enumerate(powers) if x in s)
def minimum(w):
    return min(((w<<j)&((1<<25)-1))|(w>>(25-j)) for j in range(25))

def spectrum(representatives):
    best=[]
    actual=defaultdict(set)
    total=0
    for encoded in representatives:
        a=points(int(encoded))
        this=set()
        nbest=0
        for u in range(1,P):
            dilation=[u*x%P for x in a]
            for v in range(P):
                s={(x+v)%P for x in dilation}
                m=mask(s)
                this.add(m)
                count=(m&hbits).bit_count()
                nbest=max(nbest,count)
                if count>=13:
                    assert count==13
                    w=word_of(s)
                    if w==minimum(w):
                        assert m not in actual[w]
                        actual[w].add(m)
        assert len(this)==10100
        best.append(nbest)
        total+=len(this)
    assert total==161600
    return best,dict(actual)

def run_audit(root,levels,expected,atlas):
    with TemporaryDirectory(prefix='quarter-caps-') as folder:
        tmp=Path(folder)
        for name in ('necklaces','audit_half'):
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(root/(name+'.cpp')),
                            '-o',str(tmp/name)],check=True)
        table=tmp/'words.txt'
        with table.open('w') as out:
            subprocess.run([str(tmp/'necklaces'),'list'],stdout=out,stderr=subprocess.PIPE,check=True)
        roots=defaultdict(set)
        for line in table.read_text().splitlines():
            n,w=map(int,line.split())
            if n in levels: roots[n].add(w)
        for n in levels:
            stats=Counter()
            winners={}
            lines=subprocess.check_output([str(tmp/'audit_half'),'--quarter',str(n),str(table)],text=True)
            for line in lines.splitlines():
                fields=line.split()
                assert fields[1]=='capacity' and fields[3]=='witness'
                w,capacity=int(fields[0]),int(fields[2])
                sites=list(map(int,fields[4:]))
                assert w in roots[n] and w==minimum(w) and w.bit_count()==n
                roots[n].remove(w)
                m=mask(sites)
                assert len(set(sites))==len(sites)==capacity and all(0<=x<P for x in sites)
                assert all(x in sites for i,x in enumerate(powers) if w>>i&1)
                assert all(e&m!=e for e in progressions)
                stats[capacity]+=1
                winners[w]=capacity
            assert not roots[n]
            summary=expected['levels'][str(n)]
            assert dict(sorted(stats.items()))=={int(k):v for k,v in summary['histogram'].items()}
            best=max(stats)
            optimal=sorted(w for w,c in winners.items() if c==best)
            assert optimal==summary['maximizing_cores']
            print(f'H occupancy at least {n}. Core capacities {dict(sorted(stats.items()))}.',flush=True)
            if n==13:
                listing=tmp/'maximal.txt'
                listing.write_text(''.join(f'13 {w}\n' for w in optimal))
                output=subprocess.check_output([str(tmp/'audit_half'),'--quarter-optima','13',str(listing),'31'],text=True)
                found=defaultdict(set)
                for line in output.splitlines():
                    w,token,*rest=line.split();w=int(w)
                    assert token=='extension' and w in atlas
                    pts=set(map(int,rest));m=mask(pts)
                    assert len(rest)==len(pts)==31 and word_of(pts)==w and m not in found[w]
                    assert all(e&m!=e for e in progressions)
                    found[w].add(m)
                assert dict(found)==atlas
                print('All fourteen normalized 31-point extensions agree with the affine atlas.',flush=True)
            if n==15:
                count={}
                for capacity in sorted(stats):
                    selected=tmp/f'selected-{capacity}.txt'
                    selected.write_text(''.join(f'15 {w}\n' for w in winners if winners[w]==capacity))
                    out=subprocess.check_output([str(tmp/'audit_half'),'--quarter-optima','15',str(selected),str(capacity)],text=True)
                    for line in out.splitlines():
                        w,_,*rest=line.split();w=int(w)
                        pts=set(map(int,rest));m=mask(pts)
                        assert len(pts)==len(rest)==capacity and word_of(pts)==w
                        assert all(e&m!=e for e in progressions)
                        count[w]=count.get(w,0)+1
                assert count=={int(w):v for w,v in expected['fifteen_optimal_extension_counts'].items()}
                print('Number of optimal extensions of each 15-point core',sorted(count.items()),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('level',type=int,nargs='*',metavar='LEVEL')
    parser.add_argument('--atlas-only',action='store_true')
    args=parser.parse_args()
    if any(n not in (13,14,15) for n in args.level):
        parser.error('LEVEL must be 13, 14 or 15')
    root=Path(__file__).resolve().parent
    expected=json.loads((root/'quarter_profile.json').read_text())
    best,atlas=spectrum(expected['representative_masks'])
    assert best==expected['affine_quarter_maxima']
    assert {w:len(v) for w,v in atlas.items()}=={int(w):v for w,v in expected['thirteen_normalized_extensions'].items()}
    print('Affine quarter maxima of the sixteen representatives:',best,flush=True)
    if not args.atlas_only: run_audit(root,args.level or [15,14,13],expected,atlas)
if __name__=='__main__': main()
