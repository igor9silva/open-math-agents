"""Emit intermediate arithmetic tables and affine witnesses for Lean replay."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
import argparse

from check_exact import check, shape

HERE = Path(__file__).resolve().parent
CLASSES = HERE.parent / "classes"
P = 101
N = 437
SHIFT = 64


def pack(values, width):
    ans = 0
    for i, value in enumerate(values):
        assert 0 <= value < 1 << width, (width, value)
        ans |= value << (width*i)
    return ans


def z(x):
    return 2*x if x >= 0 else -2*x-1


def pack_z(values, width):
    return pack(map(z, values), width)


def literal(x):
    return ("-" if x < 0 else "") + hex(abs(x))


def natdef(name, value):
    return "def " + name + " : ℕ := " + hex(value) + "\n"


def natarray(name, rows):
    return "def " + name + " : Array ℕ := #[\n  " + ",\n  ".join(map(hex,rows)) + "]\n"


def make_tables():
    source = json.loads((HERE / "certificado-44.json").read_text())
    residual, upper, margin = check(source)
    reps = [(), (0,)]
    for k in (2,3,4):
        reps += sorted({shape((0,1,*xs)) for xs in combinations(range(2,P),k-2)})
    index = {s:i for i,s in enumerate(reps)}
    assert len(reps) == len(index) == len(residual) == N
    assert reps[20] == (0,1,2,3)

    def witness(S):
        S = tuple(sorted({x % P for x in S}))
        rep = shape(S)
        if len(S) < 2:
            u, v = 1, (-S[0])%P if S else 0
        else:
            for a,b in permutations(S, 2):
                u = pow((b-a)%P, -1, P)
                v = -a*u % P
                if tuple(sorted((u*x+v)%P for x in S)) == rep:
                    break
            else:
                raise ValueError(S)
        return index[rep] | (u << 9) | (v << 16)

    L = source["gram_factor"]
    u = source["kernel"]
    e = source["equalities"]
    C = [sum(x*u[(i+d)%P] for i,x in enumerate(u)) for d in range(P)]
    G = [[0]*P for _ in range(P)]
    for r,row in enumerate(L,1):
        for s,other in enumerate(L,1):
            G[r][s] = sum(x*y for x,y in zip(row,other))

    gram_w, D, ext_w = [], [], []
    gram_terms, ext_terms = [], []
    for q in range(P):
        wrow, drow, terms = [], [], []
        for b in range(P):
            w = witness((-1,1,b-q,b+q))
            weight = sum(G[r][r*q%P]*C[r*b%P] for r in range(1,51))
            wrow.append(w)
            drow.append(weight)
            terms.append((w&511,weight))
        gram_w.append(pack(wrow,23))
        D.append(pack_z(drow,64))
        gram_terms.append(terms)
    for j,s in enumerate(reps[:20]):
        row = [witness((*s,x)) for x in range(P)]
        ext_w.append(pack(row,23))
        ext_terms.append([(j,44*e[j+2])]+[(w&511,-e[j+2]) for w in row])

    leftovers = [residual[s] for s in reps]
    small = [(0,-e[0]),(20,-e[1])]
    tail_terms = small + [(j,-c) for j,c in enumerate(leftovers)]
    def evaluate(row):
        return sum(w << (SHIFT*j) for j,w in row), sum(abs(w) for j,w in row)
    receipts = [evaluate(row) for row in [*gram_terms,*ext_terms,tail_terms]]
    total_pack = sum(x for x,_ in receipts)
    total_mass = sum(x for _,x in receipts)
    assert total_pack == 0 and total_mass < 1 << SHIFT
    recombined = Counter()
    for row in [*gram_terms,*ext_terms,tail_terms]:
        for tag,weight in row:
            recombined[tag] += weight
    assert all(not x for x in recombined.values())
    content = """import LeituraDasIncidencias

/-! Integer inputs, compressed normal-form witnesses and intermediate
tables for the cyclic four-term certificate. Each table used in the proof
is subsequently checked against its defining identity. -/
namespace Erdos142Gram101
set_option maxRecDepth 20000
"""
    content += natdef("waveData",pack_z(u,6))
    content += natarray("factorRows",[0]+[pack_z(row,32) for row in L])
    content += natarray("productRows",[pack_z(row,56) for row in G[:51]])
    content += natdef("correlationData",pack_z(C,16))
    content += natdef("shapeData",pack([pack([x+1 for x in s],7) for s in reps],28))
    content += natarray("affineRows",gram_w)
    content += natarray("momentRows",D)
    content += natarray("extensionWitnesses",ext_w)
    content += natdef("multiplierData",pack_z(e,64))
    content += natdef("residualData",pack_z(leftovers,64))
    content += "end Erdos142Gram101\n"
    (CLASSES / "DadosInteirosDasIncidencias.lean").write_text(content)

    receipt = """import LeituraDasIncidencias

/-! Signed positional sums and absolute masses per independent verification row. -/
namespace Erdos142Gram101
"""
    # Fixed-width words per signed receipt are kept as positive or negative
    # magnitudes. A hexadecimal literal is a kernel integer, independent of Python.
    for name, rows in [("gram",receipts[:P]),("ext",receipts[P:-1])]:
        receipt += "def "+name+"Packed : Array ℤ := #[\n  "+",\n  ".join(literal(x) for x,_ in rows)+"]\n"
        receipt += "def "+name+"Mass : Array ℤ := #["+ ",".join(str(x) for _,x in rows)+"]\n"
    receipt += "def tailPacked : ℤ := "+literal(receipts[-1][0])+"\n"
    receipt += "def tailMass : ℤ := "+str(receipts[-1][1])+"\nend Erdos142Gram101\n"
    (CLASSES / "SaldosNumericosDasIncidencias.lean").write_text(receipt)
    print("shapes",len(reps),"tags",len(gram_w)*101+len(ext_w)*101,"signed mass",total_mass,
          "margin",margin,"upper",upper)

if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("out", type=Path, help="directory for the two generated Lean tables")
    CLASSES = args.parse_args().out
    CLASSES.mkdir(parents=True,exist_ok=True)
    make_tables()
