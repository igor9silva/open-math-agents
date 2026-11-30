"""Verify successive cyclic-window capacities by witnesses and SAT refutations.

The only numerical assumptions used to construct a width's SAT instance are
the already verified capacities of strictly smaller windows. A strict increase
needs only a witness, since deleting the last point bounds the increase by one.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

from window_cnf import Formula, opposite


def pairs_edges(m, w):
    edges = set()
    for a in range(w):
        for b in range(w):
            if a == b:
                continue
            c, d = (2*b-a)%m, (3*b-2*a)%m
            if c<w and d<w:
                edges.add(tuple(sorted({a,b,c,d})))
    return sorted(edges)


def instance(m, w, cap):
    k = cap[-1]+1
    formula = Formula(w)
    for edge in pairs_edges(m,w):
        formula.add(*[-p-1 for p in edge])
    formula.add(1)
    formula.add(w)

    def bounds(i):
        if i==0: return (0,0)
        if i==w: return (k,k)
        return (max(1,k-cap[w-i]), min(cap[i],k-1))

    rows = []
    for i in range(w+1):
        lo,hi = bounds(i)
        if lo>hi:
            formula.add()
            return formula
        rows.append([formula.literal() for _ in range(lo+1,hi+1)])
    def at(i,j):
        lo,hi = bounds(i)
        if j<=lo: return True
        if j>hi: return False
        return rows[i][j-lo-1]
    for i in range(1,w+1):
        lo,hi = bounds(i)
        for j in range(max(1,lo),hi+2):
            v,a,b = at(i,j),at(i-1,j),at(i-1,j-1)
            formula.add(opposite(a),v)
            formula.add(-i,opposite(b),v)
            formula.add(opposite(v),a,i)
            formula.add(opposite(v),a,b)
            formula.add(opposite(v),at(i,j-1))
    # Every subinterval is a translated shorter cyclic window. The relation
    # count[right] <= count[left]+cap[right-left] is a difference constraint.
    for left in range(1,w-1):
        lo,hi = bounds(left)
        for right in range(left+1,w):
            c = cap[right-left]
            for j in range(lo,hi+1):
                formula.add(opposite(at(right,j+c+1)),at(left,j+1))
    return formula


def verify_witness(m,w,size,word):
    if word<0 or word.bit_length()>w or word.bit_count()!=size:
        raise ValueError(f'wrong witness size at width {w}')
    if any(all(word>>p&1 for p in edge) for edge in pairs_edges(m,w)):
        raise ValueError(f'arithmetic progression at width {w}')


def digest(path):
    h=sha256()
    with path.open('rb') as stream:
        for data in iter(lambda:stream.read(1<<20),b''):
            h.update(data)
    return h.hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('modulus',type=int)
    p.add_argument('profile',type=Path)
    p.add_argument('certificates',type=Path)
    p.add_argument('--solver',required=True,type=Path)
    p.add_argument('--upto',type=int)
    p.add_argument('--lean',type=Path,help='Lean executable for Std LRAT replay')
    p.add_argument('--checker',type=Path,help='CheckQuarticLRAT.lean')
    args=p.parse_args()
    if bool(args.lean)!=bool(args.checker): p.error('--lean and --checker go together')
    out=args.certificates
    out.mkdir(parents=True,exist_ok=True)
    cap=[0]
    rows=args.profile.read_text().splitlines()
    if args.upto and len(rows)<args.upto:
        raise ValueError('incomplete input profile')
    for row in rows[:args.upto]:
        w,size,word,_=map(int,row.split())
        if w!=len(cap) or size not in [cap[-1],cap[-1]+1]:
            raise ValueError('widths or increases are not consecutive')
        verify_witness(args.modulus,w,size,word)
        if size==cap[-1]:
            formula=instance(args.modulus,w,cap)
            cnf=out/f'{w}.cnf'
            lrat=out/f'{w}.lrat'
            stamp=out/f'{w}.sha256'
            formula.output(cnf)
            expected=[digest(cnf),digest(lrat)] if lrat.exists() and lrat.stat().st_size and stamp.exists() else None
            if expected is None or expected!=stamp.read_text().split():
                if () in formula.clauses:
                    # The solver can stop without emitting actions when the
                    # input already contains the empty clause. Give the
                    # standard one-action RUP certificate for that clause.
                    source=formula.clauses.index(())+1
                    lrat.write_text(f'{len(formula.clauses)+1} 0 {source} 0\n')
                else:
                    with (out/f'{w}.log').open('w') as stream:
                        proc=subprocess.run([args.solver,'-q','--lrat','--no-binary',cnf,lrat],stdout=stream)
                    if proc.returncode!=20:
                        raise ValueError(f'expected a refutation at width {w}, got {proc.returncode}')
                stamp.write_text(digest(cnf)+' '+digest(lrat)+'\n')
            if args.lean:
                proc=subprocess.run([args.lean,'--run',args.checker,cnf,lrat],
                                    text=True,stdout=subprocess.PIPE,check=True)
                if 'LRAT checker accepted' not in proc.stdout:
                    raise ValueError(f'missing LRAT acceptance at width {w}')
                (out/f'{w}.checked').write_text(stamp.read_text()+proc.stdout)
            print(w,size,'refutation',len(formula.clauses),lrat.stat().st_size,flush=True)
        else:
            print(w,size,'witness',word,flush=True)
        cap.append(size)


if __name__=='__main__':main()
