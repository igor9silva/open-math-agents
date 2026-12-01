"""Verify the four boundary intervals by pulling progressions back to possible triples."""
from collections import defaultdict
from itertools import product


def audit(width,step,target):
    n = width-2*step
    pair, triple, quadruple = [defaultdict(int) for _ in range(3)]
    tables = [None,None,pair,triple,quadruple]
    for d in range(1,(width-1)//3+1):
        for a in range(width-3*d):
            origins = [[y for j in range(3) if 0 <= (y := a+i*d-j*step) < n] for i in range(4)]
            for assignment in product(*origins):
                group = frozenset(assignment)
                if len(group) < 2:
                    raise ValueError("one triple contains four distinct points")
                for x in group:
                    key = tuple(sorted(group-{x}))
                    tables[len(group)][key] |= 1<<x
    solutions = []

    def visit(selected, candidates):
        if len(selected)==target:
            solutions.append(selected)
            return
        while len(selected)+candidates.bit_count()>=target:
            b = candidates & -candidates
            x = b.bit_length()-1
            candidates ^= b
            blocked = pair.get((x,),0)
            for j,y in enumerate(selected):
                blocked |= triple.get((y,x),0)
                for z in selected[:j]:
                    blocked |= quadruple.get((z,y,x),0)
            visit((*selected,x), candidates & ~blocked)
    visit((), (1<<n)-1)
    return solutions


if __name__=="__main__":
    for k,n in [(8,45),(8,46),(9,54),(9,55)]:
        found = [(s,r) for s in range(1,(n+1)//2) for r in audit(n,s,k)]
        edges = [{a+j*d for j in range(4)} for d in range(1,(n-1)//3+1) for a in range(n-3*d)]
        for s,t in found:
            base = {x+i*s for x in t for i in range(3)}
            if any(not any(e <= base|{y} for e in edges) for y in range(n) if y not in base):
                raise ValueError("additional site in a minimum-width configuration")
        print(k,n,len(found),found,flush=True)
