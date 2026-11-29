"""Finite computations used in the first-retained-site proof. Python 3.10+."""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from math import isqrt, lcm
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory


def primes(high):
    return [n for n in range(5, high+1) if all(n % i for i in range(2, isqrt(n)+1))]


def cover_by_distances(p, steps):
    """Branch on every possible distance intercepting the first unmet step."""
    @cache
    def solve(todo, left):
        if not todo:
            return ()
        if left == 0:
            return None
        first = todo[0]
        for t in range(1,p):
            distance = t*first
            later = tuple(d for d in todo if distance % d or distance//d >= p)
            result = solve(later, left-1)
            if result is not None:
                return (distance,)+result
        return None
    return solve(tuple(steps), 3)


def cover_by_partitions(p, steps):
    """Independent check. Each of three assigned groups needs a common multiple."""
    @cache
    def solve(todo, groups):
        if not todo:
            return True
        d = todo[-1]
        for i in range(min(len(groups)+1, 3)):
            old, smallest = groups[i] if i < len(groups) else (1,d)
            updated = (lcm(old,d), min(smallest,d))
            if updated[0] > (p-1)*updated[1]:
                continue
            nxt = tuple(sorted(groups[:i]+(updated,)+groups[i+1:]))
            if solve(todo[:-1], nxt):
                return True
        return False
    return solve(tuple(steps), ())


def short_traces(p, a):
    """Normalize the first singleton column to p. Record every possible trace."""
    out = []
    def add(cols, two_drops):
        if len(cols) == a:
            out.append(tuple(cols))
            return
        for c in range(1,cols[-1]+1):
            drop = cols[-1]-c
            if drop == 2 and two_drops == 3:
                continue
            for k in range(1,len(cols)+1):
                delta = cols[-k]-c
                if delta % k:
                    break
                # Any two rows k apart fit in some block of d rows for k<d≤a.
                if any((k*p-delta) % d == 0 for d in range(k+1,a+1)):
                    break
            else:
                add(cols+[c],two_drops+int(drop==2))
    add([p],0)
    return out


def verify_direct(p, exe):
    n, budget = p*(p-1)+3, p+1
    result = subprocess.run([exe, str(p), str(n), str(budget)], capture_output=True, text=True, check=True)
    assert result.stdout.startswith(f'exhausted k={p} n={n} budget={budget} nodes '), result.stdout
    return n


def literal(k,n,budget):
    edges = [[a+i*d for i in range(k)] for d in range(1,(n-1)//(k-1)+1) for a in range(1,n-(k-1)*d+1)]
    return any(all(any(x in s for x in e) for e in edges) for s in map(set, combinations(range(1,n+1),budget)))


def verify():
    small = [41,43,47,53,59,61]
    for p in small:
        a = (p-1)//3
        assert short_traces(p,a) == [(p,)*a], p
    print('Only constant normalized singleton traces at',small, flush=True)
    direct, by_lcm = [], []
    for p in primes(255):
        if p < 41:
            continue
        a = (p-1)//3
        if p >= 64:
            u = isqrt(p)
            assert a >= 2*(u+1)+1 and 4*(a-1)-6 >= p
        steps = tuple(range(1,a+1))
        if lcm(*steps) > ((p-1)*a)**3:
            by_lcm.append(p)
        else:
            assert cover_by_distances(p,steps) is None, p
            assert not cover_by_partitions(p,steps), p
            direct.append(p)
    print('Both divisor-cover searches exclude',direct, flush=True)
    print('Exact least common multiples exclude the other',len(by_lcm),'primes below 256.',flush=True)
    for p in [11,17,29,37]:
        a = (p-1)//3
        assert cover_by_partitions(p,range(1,a+1)) == (cover_by_distances(p,range(1,a+1)) is not None)
    assert 2**8 > 21*(8+1)+3
    print('The power-of-two comparison begins at 256.',flush=True)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--small-search',action='store_true',help='also exhaust all full-interval transversals at primes 5 through 37')
    parser.add_argument('--band-search',action='store_true',help='independently exhaust the ten small primes by completing rows from a singleton band')
    args = parser.parse_args()
    verify()
    if args.small_search:
        with TemporaryDirectory() as td:
            exe = Path(td)/'ray_search'
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(Path(__file__).with_name('ray_search.cpp')),'-o',str(exe)],check=True)
            for k in [3,4,5]:
                for n in range(k,12):
                    for b in range(min(4,n)+1):
                        got = subprocess.check_output([exe,str(k),str(n),str(b)],text=True).splitlines()[-1].startswith('found ')
                        assert got == literal(k,n,b), (k,n,b)
            for p in primes(37):
                print('All affordable transversals exhausted at p =',p,'and n =',verify_direct(p,exe),flush=True)

    if args.band_search:
        with TemporaryDirectory() as td:
            exe = Path(td)/'band_search'
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(Path(__file__).with_name('band_search.cpp')),'-o',str(exe)],check=True)
            for p in primes(37):
                witness = subprocess.check_output([exe,str(p),'2'],text=True).splitlines()
                assert witness[0].startswith('found ') and len(witness)==2
                holes=set(map(int,witness[1].split()))
                n=p*(p-1)+2
                assert len(holes) <= p+1 and all(1<=x<=n for x in holes)
                assert all(any(a+i*d in holes for i in range(p)) for d in range(1,(n-1)//(p-1)+1) for a in range(1,n-(p-1)*d+1))
                run = subprocess.check_output([exe,str(p)],text=True).splitlines()
                assert len(run)==1 and run[0].startswith('exhausted '+str(p)+' seeds '), run
                print('Independent band search:',run[0],flush=True)
