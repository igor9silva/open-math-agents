"""Build the concrete integer data for Lean's quartic Gram and ten-site window certificate."""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import argparse,json

from check_exact import shape
from check_window import selected,verify

P=101
N=437

def pack(values,width):
    value=0
    for i,x in enumerate(values):
        assert 0<=x<1<<width
        value|=x<<(width*i)
    return value

def zpack(values,width):
    return pack((2*x if x>=0 else -2*x-1 for x in values),width)

def signed_literal(x):
    return ("-" if x<0 else "")+hex(abs(x))

def array(name,values,typ="ℕ"):
    return f"def {name} : Array {typ} := #[\n  "+",\n  ".join(map(signed_literal,values))+"]\n"

def emit(certificate,dest):
    data=json.loads(certificate.read_text())
    residual=verify(data)
    assert not data["flag_multipliers"]
    m,n=data["excluded_size"],data["window"]
    assert m==43 and n==10
    shapes=sorted(residual,key=lambda s:(len(s),s))
    index={s:i for i,s in enumerate(shapes)}
    assert len(shapes)==N and shapes[20]==(0,1,2,3)
    def tag(points):
        return index[shape(points)]
    def witness(points):
        s=tuple(sorted({x%P for x in points}))
        canonical=shape(s)
        if len(s)<2:
            u,v=1,(-s[0])%P if s else 0
        else:
            for a,b in permutations(s,2):
                u=pow((b-a)%P,-1,P)
                v=-a*u%P
                if tuple(sorted((u*x+v)%P for x in s))==canonical:
                    break
            else:
                raise ValueError(s)
        return index[canonical]|(u<<9)|(v<<16)

    u,L,e=data["kernel"],data["gram_factor"],data["equalities"]
    C=[sum(u[i]*u[(i+d)%P] for i in range(P)) for d in range(P)]
    G=[[0]*P for _ in range(P)]
    for i,row in enumerate(L,1):
        for j,other in enumerate(L,1):
            G[i][j]=sum(x*y for x,y in zip(row,other))
    D=[]
    gram=[]
    for q in range(P):
        row=[sum(G[r][r*q%P]*C[r*b%P] for r in range(1,51)) for b in range(P)]
        D.append(zpack(row,64))
        gram.append([(tag((-1,1,b-q,b+q)),w) for b,w in enumerate(row)])
    ext=[[(j,m*e[j+2])]+[(tag((*s,x)),-e[j+2]) for x in range(P)] for j,s in enumerate(shapes[:20])]
    pieces=[(mask,w,witness(selected(mask,n))) for mask,w in data["window_terms"]]
    other=[(0,-e[0]),(20,-e[1])]+[(i,-residual[s]) for i,s in enumerate(shapes)]+[(v&511,-w) for _,w,v in pieces]
    def receipt(row):
        return sum(w<<(64*i) for i,w in row),sum(abs(w) for _,w in row)
    rows=[receipt(row) for row in [*gram,*ext,other]]
    assert sum(x for x,_ in rows)==0
    mass=sum(w for _,w in rows)
    assert mass<1<<64
    print("Signed positional mass",mass,flush=True)
    dest.mkdir(parents=True,exist_ok=True)
    head="""import SaldosDeMomentosComJanela

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
"""
    main=head
    main+=array("factors",[0]+[zpack(row,32) for row in L])
    main+=array("products",[zpack(G[i],56) for i in range(51)])
    main+=array("moments",D)
    main+="def pieces : List Piece := [\n  "+",\n  ".join(f"⟨{mask},{w},{v}⟩" for mask,w,v in pieces)+"]\n"
    main+=f"""def model : Model where
  target := {m}
  wave i := signed 6 i {hex(zpack(u,6))}
  factor j r := signed 32 j (factors.getD r 0)
  product r s := signed 56 s (products.getD r 0)
  correlation d := signed 16 d {hex(zpack(C,16))}
  moment q b := signed 64 b (moments.getD q 0)
  multiplier i := signed 64 i {hex(zpack(e,64))}
  residual i := signed 64 i.val {hex(zpack([residual[s] for s in shapes],64))}
  pieces := pieces
def bound : ℤ := {data["window_max"]}
"""
    steps=[(a,d) for d in range(1,(n-1)//3+1) for a in range(n-3*d)]
    main+="def steps : List (ℕ×ℕ) := ["+",".join(f"({a},{d})" for a,d in steps)+"]\n"
    main+="\nend Erdos142Window42\n"
    (dest/"DadosDaJanelaDez.lean").write_text(main)
    receipt_table=head.replace("import SaldosDeMomentosComJanela","import DadosDaJanelaDez")
    for name,rr in [("g",rows[:P]),("e",rows[P:-1])]:
        receipt_table+=array(name+"Value",[x for x,_ in rr],"ℤ")
        receipt_table+=array(name+"Size",[x for _,x in rr],"ℤ")
    receipt_table+=f"""def receipts : Receipts where
  gramPacked i := gValue.getD i 0
  gramMass i := gSize.getD i 0
  extPacked i := eValue.getD i 0
  extMass i := eSize.getD i 0
  otherPacked := {signed_literal(rows[-1][0])}
  otherMass := {rows[-1][1]}
def gramPage (q : ℕ) := model.mulTest q && model.sumTest q &&
  receiptTest (model.squares q) (receipts.gramPacked q) (receipts.gramMass q)
def wordOK (w : ℕ) := forbidden steps w || decide (localValue pieces w≤bound)
end Erdos142Window42
"""
    (dest/"SaldosDaJanelaDez.lean").write_text(receipt_table)

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("certificate",type=Path)
    a.add_argument("out",type=Path)
    args=a.parse_args()
    emit(args.certificate,args.out)
