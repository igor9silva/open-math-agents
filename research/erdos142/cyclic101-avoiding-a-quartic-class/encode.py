"""Encode free subsets avoiding the fourth coset, with optional occupancies and rotation choice."""
from argparse import ArgumentParser
from pathlib import Path

P=101
H=[pow(16,i,P) for i in range(25)]
GROUPS=[[s*x%P for x in H] for s in (1,2,4,8)]
EDGES=sorted({tuple(sorted((a+i*d)%P for i in range(4))) for a in range(P) for d in range(1,P)})


class Encoding:
    def __init__(self):
        self.variables=P
        self.clauses=[]

    def new(self):
        self.variables+=1
        return self.variables

    def totalizer(self,literals,cap):
        if len(literals)<=1:return literals
        h=len(literals)//2
        a=self.totalizer(literals[:h],cap);b=self.totalizer(literals[h:],cap)
        out=[self.new() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if 0<i+j<=len(out):
                    self.clauses.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[out[i+j-1]])
                if i+j<len(out):
                    self.clauses.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-out[i+j]])
        return out

    def exact(self,xs,k):
        if k<0 or k>len(xs):
            self.clauses.append([]);return
        bits=self.totalizer(xs,k+1)
        if k:self.clauses.append([bits[k-1]])
        if k<len(bits):self.clauses.append([-bits[k]])

    def minimum_rotation(self):
        # Under multiplication by H, the first coset is rotated and every quota is preserved.
        bits=[x+1 for x in H]
        for shift in range(1,25):
            eq=None
            for i in reversed(range(25)):
                x,y=bits[i],bits[(i+shift)%25]
                prev=[] if eq is None else [-eq]
                self.clauses.append(prev+[-x,y])
                if i:
                    nxt=self.new()
                    self.clauses.append(prev+[-x,-y,nxt]);self.clauses.append(prev+[x,y,nxt])
                    eq=nxt


def main():
    cli=ArgumentParser(description=__doc__);cli.add_argument('output',type=Path)
    cli.add_argument('--quotas',nargs=3,type=int);cli.add_argument('--total',type=int,default=31)
    cli.add_argument('--origin',choices=['in','out','either'],default='in')
    cli.add_argument('--rotate',action='store_true');args=cli.parse_args()
    if args.quotas and (args.origin=='either' or sum(args.quotas)+int(args.origin=='in')!=args.total):
        cli.error('inconsistent quotas or origin')
    no=set(GROUPS[3]);yes=set()
    if args.origin=='in':yes.add(0)
    if args.origin=='out':no.add(0)
    formula=Encoding()
    formula.clauses.extend([x+1] for x in sorted(yes));formula.clauses.extend([-(x+1)] for x in sorted(no))
    formula.clauses.extend([-(x+1) for x in s if x not in yes] for s in EDGES if no.isdisjoint(s))
    if args.quotas:
        for s,k in zip(GROUPS[:3],args.quotas):formula.exact([x+1 for x in s],k)
    else:
        formula.exact([x+1 for x in range(P) if x not in no|yes],args.total-len(yes))
    if args.rotate:formula.minimum_rotation()
    args.output.write_text(f'p cnf {formula.variables} {len(formula.clauses)}\n'+''.join(
        ' '.join(map(str,c))+' 0\n' for c in formula.clauses))
    print(formula.variables,len(formula.clauses),flush=True)


if __name__=='__main__':
    main()
