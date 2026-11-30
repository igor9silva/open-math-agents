"""Compute the unique score-maximizing orientation of each supplied cyclic 31-set."""
from collections import Counter
import json
from pathlib import Path
import sys

P=101
FIELD=(1<<P)-1
H=tuple(pow(16,i,P) for i in range(25))
QUARTER=sum(1<<x for x in H)
HALF=sum(1<<x for x in set((a*a)%P for a in range(1,P)))

def points(m):
    return [i for i in range(P) if m>>i&1]

def key(m):
    return ((HALF&m).bit_count(),(QUARTER&m).bit_count(),
            -sum(1<<i for i,x in enumerate(H) if m>>x&1),-m)

def audit(r):
    sites=points(r)
    assert len(sites)==31
    ranks=Counter()
    best=None
    for u in range(1,P):
        m=sum(1<<(u*x%P) for x in sites)
        for v in range(P):
            result=key(m)
            ranks[result[:3]]+=1
            if best is None or result>best:
                best=result
                uv=u,v
            m=((m<<1)&FIELD)|(m>>(P-1))
    q,h,negative_w,negative_m=best
    m=-negative_m
    assert set(points(m))=={(uv[0]*x+uv[1])%P for x in sites}
    # Recheck through inverse coordinates and the four multiplicative cosets.
    # The result at each translation is represented directly as a subset of F_p.
    quarter=set(H)
    half={x*x%P for x in range(1,P)}
    source=set(sites)
    leaders=[]
    inputs=0
    for u in (1,2,4,8):
        for v in range(P):
            image={x for x in range(P) if (u*x+v)%P in source}
            pair=len(image&half),len(image&quarter)
            assert pair<=(q,h)
            if pair!=(q,h): continue
            for s in H:
                xs={s*x%P for x in image}
                leaders.append((sum(1<<i for i,x in enumerate(H) if x in xs),sum(1<<x for x in xs)))
            inputs+=1
    assert min(leaders)==(-negative_w,m)
    assert sum(n for (a,b,_),n in ranks.items() if (a,b)==(q,h))==25*inputs
    assert sum(w==-negative_w for w,_ in leaders)==ranks[best[:3]]
    return dict(representative=hex(r),affine_map=list(uv),points=points(m),mask=hex(m),
                squares=q,quartics=h,quartic_word=-negative_w,ties_at_both_counts=25*inputs,
                ties_at_quartic_word=ranks[best[:3]])

def main():
    if len(sys.argv)!=3:
        raise SystemExit("usage: python3 VerificaFormasAfins.py inputs.json output.json")
    inputs=json.loads(Path(sys.argv[1]).read_text())
    if isinstance(inputs,dict):inputs=inputs["representatives"]
    reps=[int(s,0) for s in inputs]
    results=[audit(r) for r in reps]
    assert len(results)==len({j['mask'] for j in results})==16
    assert len({j['quartic_word'] for j in results})==13
    assert sum(j['ties_at_both_counts']//25 for j in results)==26
    Path(sys.argv[2]).write_text(json.dumps(results,indent=2)+"\n")
    print("Verified the canonical orientations of 16 specified affine classes, in two enumerations.")

if __name__=="__main__":
    main()
