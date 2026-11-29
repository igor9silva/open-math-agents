"""Produce finite Lean certificates for local stability of the sixteen orbits.

The checker recomputes AP membership, disjointness, all branches of the outsider
search, and coverage of the 101 residues. This script is outside the proof.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path


def bits(xs):
    return sum(1 << x for x in xs)

def runs():
    E = {}
    for a in range(101):
        for d in range(1,101):
            mask=bits((a+j*d)%101 for j in range(4)); E.setdefault(mask,(a,d))
    return E

def packing(items,n,used=0,start=0):
    if not n: return ()
    for j in range(start,len(items)-n+1):
        mask,run=items[j]
        if used & mask: continue
        suffix=packing(items,n-1,used | mask,j+1)
        if suffix is not None: return (run,)+suffix
    return None

def load_rows(logs):
    reps = set()
    for path in logs:
        for line in path.read_text().splitlines():
            if line.startswith("COUNT "):
                reps.add(tuple(map(int, line.split()[2:])))
    return sorted(reps, key=lambda row: sum(1 << x for x in row))


def word(values):
    return sum((a+101*d) << (14*j) for j,(a,d) in enumerate(values))


def build(pts,geometry,h):
    base=bits(pts); separate={}; stats=Counter()
    for mask,run in geometry.items():
        separate.setdefault(mask & ~base,[]).append((mask & base,run))
    @cache
    def witnesses(Y):
        candidates=[pair for n in range(1,len(Y)+1) for selection in combinations(Y,n)
                    for pair in separate.get(bits(selection),[])]
        candidates.sort(key=lambda pair:pair[0].bit_count())
        if candidates and candidates[0][0]==0:
            return (candidates[0][1],)*(h+1)
        return packing(candidates,h+1)
    outsiders=tuple(sorted(set(range(101))-set(pts),key=lambda y:(witnesses((y,)) is None,y)))
    def visit(Y,i):
        if len(Y)+len(outsiders)-i<=h:
            stats['room']+=1; return '.room'
        proof=witnesses(Y)
        if proof is not None:
            stats['packing']+=1; return f'(V {word(proof)})'
        if len(Y)>h or i==len(outsiders):
            raise ValueError(f'No packing for {Y} in {pts}')
        x=outsiders[i]; yes=visit(Y+(x,),i+1); no=visit(Y,i+1)
        stats['split']+=1
        return f'(.split {yes} {no})'
    return base,outsiders,visit((),0),stats


def emit(log,dest,h):
    dest.mkdir(exist_ok=True); prefix=f'Local{h}'; geometry=runs(); summary=Counter()
    for i,pts in enumerate(load_rows([log])):
        base,L,tree,stats=build(pts,geometry,h); summary.update(stats)
        name=f'{prefix}Part{i:03d}'
        text=f'''import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class {i} and deletion budget {h}. -/
namespace {name}
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range {h+1}).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [{','.join(map(str,L))}]
private def certificate : Tree := {tree}

private theorem verified : checkFast {h} {base} certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support {base}=representative {i} := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative {i} → x∈left := by decide +kernel

theorem stable {{A : Finset G}} (free : Free A) (loss : (representative {i} \\ A).card≤{h}) :
    (A \\ representative {i}).card≤{h} := start_word free loss base_ok outside_ok verified

#print axioms stable
end {name}
'''
        (dest/(name+'.lean')).write_text(text)
        print(i,dict(stats),flush=True)
    names=[f'{prefix}Part{i:03d}' for i in range(16)]
    aggregate='\n'.join('import '+name for name in names)+f'''

namespace {prefix}Result
open Finset Erdos142Reduction Erdos142Classes

theorem stable (i : Fin 16) {{A : Finset G}} (free : Free A)
    (loss : (representative i \\ A).card≤{h}) : (A \\ representative i).card≤{h} := by
  fin_cases i
'''+''.join('  · exact '+name+'.stable free loss\n' for name in names)+f'\n#print axioms stable\nend {prefix}Result\n'
    (dest/(prefix+'Result.lean')).write_text(aggregate)
    print('total',dict(summary),flush=True)

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('log',type=Path); parser.add_argument('destination',type=Path)
    parser.add_argument('budget',type=int)
    a=parser.parse_args();emit(a.log,a.destination,a.budget)
