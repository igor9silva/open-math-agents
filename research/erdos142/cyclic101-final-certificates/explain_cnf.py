"""Supply verifiable arithmetic or progression explanations for an existing CNF."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path


def dimacs(path):
    rows=[s.split() for s in path.read_text().splitlines() if s.strip() and not s.startswith('c')]
    p,cnf,nv,nc=rows.pop(0)
    if (p,cnf)!=('p','cnf') or len(rows)!=int(nc):
        raise ValueError('bad DIMACS header')
    clauses=[]
    for row in rows:
        v=list(map(int,row))
        if not v or v[-1]!=0 or any(x==0 or abs(x)>int(nv) for x in v[:-1]):
            raise ValueError('bad clause')
        clauses.append(v[:-1])
    return int(nv),clauses


def labels(width, target, caps):
    # Labels give meanings to auxiliary variables. The Lean proof accepts any
    # labels that explain every clause, independent of the numbering scheme.
    aux=[]
    for i in range(width+1):
        lo,hi=(0,0) if i==0 else (target,target) if i==width else (
            max(1,target-caps[width-i]),min(caps[i],target-1))
        if lo>hi:break
        aux.extend((i,0,-j) for j in range(lo+1,hi+1))
    return aux


def shortest_paths(width, k, caps):
    n=width+1
    inf=10**8
    distance=[[inf]*n for _ in range(n)]
    paths=[[None]*n for _ in range(n)]
    def add(u,v,c):
        if c<distance[u][v]:
            distance[u][v]=c
            paths[u][v]=[(u,v,c)]
    for u in range(n):
        for v in range(n):
            if v<=u:add(u,v,0)
            if u<=v and v-u<width:add(u,v,caps[v-u])
    add(0,width,k)
    add(width,0,-k)
    add(1,0,-1)
    add(width,width-1,-1)
    # A negative cycle in the base bounds explains even an empty clause.
    for mid in range(n):
        for u in range(n):
            for v in range(n):
                a,b=paths[u][mid],paths[mid][v]
                if a is not None and b is not None and distance[u][mid]+distance[mid][v]<distance[u][v]:
                    distance[u][v]=distance[u][mid]+distance[mid][v]
                    paths[u][v]=a+b
                    if u==v and distance[u][v]<0:
                        return None,paths[u][v]
    return (paths,distance),None


def negative_cycle(graph, assumptions):
    paths,dist=graph
    # Any cycle uses at most one copy of each assumed edge. Between consecutive
    # assumed edges choose a shortest path using the globally valid bounds.
    from itertools import permutations
    for length in range(1,len(assumptions)+1):
        for es in permutations(assumptions,length):
            if es[0]!=min(es):continue
            following=es[1:]+es[:1]
            if sum(e[2]+dist[e[1]][f[0]] for e,f in zip(es,following))>=0:continue
            cycle=[]
            for e,f in zip(es,following):
                cycle.append(e)
                if e[1]!=f[0]:cycle.extend(paths[e[1]][f[0]])
            return cycle
    raise ValueError(f'no arithmetic explanation with assumed edges {assumptions}')


def explain(m,width,caps,formula,known,cube=()):
    target=caps[-1]+1
    nv,clauses=dimacs(formula)
    if any(v==0 or abs(v)>nv for v in cube) or len({abs(v) for v in cube})!=len(cube):
        raise ValueError('invalid or repeated split variable')
    aux=labels(width,target,caps)
    if len(aux)+width!=nv:raise ValueError('auxiliary numbering inconsistent with formula')
    keys=[(i+1,i,-1) for i in range(width)]+aux
    graph,always=shortest_paths(width,target,caps)
    aps={}
    for a in range(m):
        for d in range(1,m):
            e=tuple(sorted({(a+i*d)%m for i in range(4)}))
            if e[-1]<width:aps.setdefault(tuple(-x-1 for x in e),(a,d))
    exclusions={tuple(-x-1 for x in sorted(d)):i for i,d in enumerate(known)}
    reasons=[]
    for idx,clause in enumerate(clauses):
        normalized=tuple(sorted(set(clause),reverse=True))
        if always: reason=[0,always[0][0],always]
        elif normalized in aps: reason=[1,*aps[normalized]]
        elif normalized in exclusions:reason=[2,exclusions[normalized]]
        elif len(normalized)==1 and normalized[0] in cube:
            literal=normalized[0]
            reason=[3,abs(literal)-1,literal>0]
        else:
            constraints=[]
            for lit in clause:
                u,v,c=keys[abs(lit)-1]
                constraints.append((v,u,-c-1) if lit>0 else (u,v,c))
            try:cycle=negative_cycle(graph,tuple(set(constraints)))
            except ValueError as exc:raise ValueError(f'clause {idx+1}, {clause}') from exc
            reason=[0,cycle[0][0],cycle]
        reasons.append(reason)
    return dict(modulus=m,width=width,target=target,capacities=caps,
                auxiliary=aux,excluded=known,cube=[[abs(v)-1,v>0] for v in cube],reasons=reasons)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('modulus',type=int)
    p.add_argument('width',type=int)
    p.add_argument('profile',type=Path)
    p.add_argument('cnf',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--exclude',type=Path,help='completed enumeration, with lines of the form set MASK')
    p.add_argument('--cube',nargs='*',type=int,default=[],help='signed DIMACS assumptions for this split case')
    a=p.parse_args()
    rows=[list(map(int,l.split())) for l in a.profile.read_text().splitlines()[:a.width-1]]
    if [r[0] for r in rows]!=list(range(1,a.width)):raise ValueError('incomplete prefix')
    caps=[0]+[r[1] for r in rows]
    known=[]
    if a.exclude:
        for line in a.exclude.read_text().splitlines():
            if line.startswith('set '):
                bits=int(line.split()[1])
                known.append([i for i in range(bits.bit_length()) if bits>>i&1])
    result=explain(a.modulus,a.width,caps,a.cnf,known,a.cube)
    a.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('Width',a.width,'clauses by reason',dict(Counter(row[0] for row in result['reasons'])))


if __name__=='__main__':main()
