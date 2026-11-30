"""Rebuild the quarter-normalized search for a 4-progression-free 32-set."""
import argparse
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', nargs='?', type=int, default=32, choices=range(32,43,2))
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 32:
        parser.error('--jobs must be between 1 and 32')
    root = Path(__file__).resolve().parent
    expected = json.loads((root/'global_counts.json').read_text())[str(args.target)]
    half_min, quarter_min = expected['half'], expected['quarter']
    m, k = args.target, half_min
    assert 101*100*(k-1)**2 + 2500*m*(m-1) < 10000*m*(k-1)
    assert 2*(quarter_min-1) < k
    with TemporaryDirectory(prefix='four-term-101-') as tmp:
        tmp = Path(tmp)
        for name in ('necklaces','global_search'):
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                            str(root/(name+'.cpp')),'-o',str(tmp/name)],check=True)
        table = tmp/'quarter.txt'
        with table.open('w') as out:
            stats = subprocess.run([str(tmp/'necklaces'),'list'],stdout=out,
                stderr=subprocess.PIPE,text=True,check=True).stderr
        assert stats.startswith('edge classes 2\n') and stats.rstrip().endswith('15 150 6')
        # A planted positive control uses a known 31-set and requires the
        # program to rediscover a set through its ordinary extension search.
        example = set(json.loads((root/'profile.json').read_text())['22']['witness'])
        points = [pow(16,i,101) for i in range(25)]
        squares = {x*x%101 for x in range(1,101)}
        transformed = [set(x*d%101 for x in example) for d in sorted(squares)]
        def word(a):
            return sum(1<<i for i,p in enumerate(points) if p in a)
        planted = min((a for a in transformed if len(a&set(points))>=11),key=word)
        control = tmp/'positive.txt'
        control.write_text(f'{len(planted&set(points))} {word(planted)}\n')
        p = subprocess.run([str(tmp/'global_search'),'31','22','11',str(control)],
                           stdout=subprocess.PIPE,text=True)
        assert p.returncode == 3 and p.stdout.startswith('witness ')
        found = set(map(int,p.stdout.split()[1:]))
        assert found<=set(range(101)) and len(found)>=31 and len(found&squares)>=22
        assert word(planted)==word(found)
        assert all(any((a+i*d)%101 not in found for i in range(4))
                   for d in range(1,101) for a in range(101))
        def shard(j):
            cmd = [str(tmp/'global_search'),str(m),str(k),str(quarter_min),
                   str(table),str(j),str(args.jobs)]
            return [list(map(int,line.split())) for line in
                    subprocess.check_output(cmd,text=True).splitlines()]
        totals = {}
        with ThreadPoolExecutor(args.jobs) as workers:
            for rows in workers.map(shard,range(args.jobs)):
                for size,count,nodes,worst,full in rows:
                    prev = totals.setdefault(str(size),[0,0,0,0])
                    prev[0] += count
                    prev[1] += nodes
                    prev[2] = max(prev[2],worst)
                    prev[3] += full
        assert totals == expected['by_quarter_size'], (totals,expected)
        print(f'No admissible {m}-set. Checked {sum(t[0] for t in totals.values()):,} '
              f'quarter orbits and {sum(t[1] for t in totals.values()):,} search nodes. '
              'Positive 31-point control passed.',flush=True)


if __name__ == '__main__':
    main()
