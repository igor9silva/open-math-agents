import TabelaQuadratica

/-! A bit in each column represents one candidate subset. The same Boolean
circuit tests every assignment in a page, including the cardinality bound. -/
namespace Erdos142ParallelSets
open Erdos142BitSliced
set_option maxHeartbeats 1800000

inductive Counter where
  | site (i : ℕ)
  | plus (left right : Counter)

def Counter.sites : Counter → List ℕ
  | .site i => [i]
  | .plus l r => l.sites ++ r.sites

def Counter.planes (col : ℕ→ℕ) : Counter → List ℕ
  | .site i => [col i]
  | .plus l r => addPlanes (l.planes col) (r.planes col) 0

theorem count_exact (s : Counter) (col : ℕ→ℕ) (j : ℕ) :
    place (s.planes col) j=(s.sites.filter (fun i => (col i).testBit j)).length := by
  induction s with
  | site i => cases h : (col i).testBit j <;> simp [Counter.planes,Counter.sites,place,h]
  | plus l r ih jh => simp [Counter.planes,Counter.sites,List.filter_append,add_exact,ih,jh]

theorem read_plane (ws : List ℕ) (j k : ℕ) :
    (place ws j).testBit k=(ws.getD k 0).testBit j := by
  induction ws generalizing k with
  | nil => simp [place]
  | cons a as ih =>
    cases k with
    | zero => cases h : a.testBit j <;> simp [place,h,Nat.testBit_zero,Nat.add_mod]
    | succ k =>
      rw [Nat.testBit_succ,place]
      have small : (a.testBit j).toNat < 2 := by cases a.testBit j <;> decide
      have half : ((a.testBit j).toNat+2*place as j)/2=place as j := by omega
      simpa only [half,List.getD_cons_succ] using ih k

structure Edge where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

def Edge.selected (v : ℕ→Bool) (e : Edge) := v e.a && v e.b && v e.c && v e.d
def Edge.word (col : ℕ→ℕ) (e : Edge) := col e.a &&& col e.b &&& col e.c &&& col e.d
def bad (col : ℕ→ℕ) : List Edge → ℕ
  | [] => 0
  | e::es => e.word col ||| bad col es

theorem bad_exact (es : List Edge) (col : ℕ→ℕ) (j : ℕ) :
    (bad col es).testBit j=es.any (Edge.selected (fun i => (col i).testBit j)) := by
  induction es with
  | nil => simp [bad]
  | cons e es ih => simp [bad,Edge.word,Edge.selected,ih,Nat.testBit_or,Nat.testBit_and]

/-- A table for a folded coordinate list with prefix p and k free low bits. -/
def live (k b p guard : ℕ) (es : List Edge) (tree : Counter) : ℕ :=
  let col := mixedCol k b p
  ((tree.planes col).getD guard 0) &&& (allWord k ^^^ bad col es)

theorem detected {k b p j guard : ℕ} (es : List Edge) (tree : Counter) (v : ℕ→Bool)
    (small : j<2^k)
    (row : ∀ i∈tree.sites, (mixedCol k b p i).testBit j=v i)
    (edges : ∀ e∈es, e.selected (fun i => (mixedCol k b p i).testBit j)=false)
    (lo : 2^guard≤(tree.sites.filter v).length)
    (hi : (tree.sites.filter v).length<2^(guard+1)) : (live k b p guard es tree).testBit j=true := by
  let col := mixedCol k b p
  have eq : (tree.sites.filter (fun i => (col i).testBit j))=tree.sites.filter v :=
    List.filter_congr (fun _ h => row _ h)
  have h:=Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lo hi
  rw [←eq,←count_exact,read_plane] at h
  have none : (bad col es).testBit j=false := by
    rw [bad_exact,List.any_eq_false]
    intro e he
    rw [show e.selected (fun i => (col i).testBit j)=false from edges e he]
    decide
  simp only [live,←show col=mixedCol k b p from rfl,Nat.testBit_and,Nat.testBit_xor,h,
    allWord,Nat.testBit_two_pow_sub_one,decide_eq_true small,none]
  decide

end Erdos142ParallelSets
