"""Exact SAT model for a cyclic four-progression-free set in one interval."""
from argparse import ArgumentParser
from pathlib import Path


class Formula:
    def __init__(self, sites):
        self.last = sites
        self.clauses = []

    def literal(self):
        self.last += 1
        return self.last

    def add(self, *clause):
        if not any(v is True for v in clause):
            self.clauses.append(tuple(x for x in clause if not isinstance(x,bool)))

    def output(self, path):
        with path.open('w') as stream:
            print('p cnf', self.last, len(self.clauses), file=stream)
            for clause in self.clauses:
                print(*clause, 0, file=stream)


def opposite(v):
    return not v if isinstance(v,bool) else -v


def prefix_counts(f, xs, target):
    """Return the literals 'at least j of the first i variables'."""
    data = {}
    def at(i,j):
        if j <= 0:
            return True
        if j > min(i,target):
            return False
        return data[i,j]
    for i,x in enumerate(xs,1):
        for j in range(1,min(i,target)+1):
            v = data[i,j] = f.literal()
            a,b = at(i-1,j),at(i-1,j-1)
            f.add(opposite(a),v)
            f.add(-x,opposite(b),v)
            f.add(-v,a,x)
            f.add(-v,a,b)
            f.add(-v,at(i,j-1))
    return at


def small_capacities(n=16):
    edges = [sum(1 << (x+j*d) for j in range(4))
             for d in range(1,n) for x in range(n-3*d)]
    best = [0]*(n+1)
    for mask in range(1,1<<n):
        w = mask.bit_length()
        if mask.bit_count()>best[w] and all(mask & e != e for e in edges):
            best[w] = mask.bit_count()
    for w in range(1,n+1):
        best[w] = max(best[w], best[w-1])
    return best


def cyclic_edges(m,width):
    all_edges = {tuple(sorted({(a+j*d)%m for j in range(4)}))
                 for a in range(m) for d in range(1,m)}
    return sorted(e for e in all_edges if max(e)<width)


def encode(m,width,k,exact_end=False):
    if not 1<=k<=width<=m:
        raise ValueError('require 1 <= target <= width <= modulus')
    f = Formula(width)
    for edge in cyclic_edges(m,width):
        f.add(*[-p-1 for p in edge])
    f.add(1)
    if exact_end:
        f.add(width)
    count = prefix_counts(f, range(1,width+1), k+1)
    f.add(count(width,k))
    f.add(opposite(count(width,k+1)))
    cap = small_capacities()
    for length in range(4,len(cap)):
        if cap[length]==cap[length-1]+1:
            continue
        for start in range(width-length+1):
            for j in range(0,min(start,k)+1):
                f.add(opposite(count(start+length,j+cap[length]+1)),count(start,j+1))
    return f


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for name in ('modulus','width','target'):
        p.add_argument(name,type=int)
    p.add_argument('output',type=Path)
    p.add_argument('--both-ends',action='store_true')
    a=p.parse_args()
    encode(a.modulus,a.width,a.target,a.both_ends).output(a.output)
