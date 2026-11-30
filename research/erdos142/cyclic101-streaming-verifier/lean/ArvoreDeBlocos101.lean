import ColoracaoDeBlocos101
import CaminhosDeColoracoesParalelas

/-! Pack every path of a finite decision tree into its own field block.
The path taken by a real set certifies the literals in one block. -/
namespace Erdos142Packed
open Finset Erdos142Reduction
open Erdos142ParallelColors (Cases splice splice_left splice_right)
set_option maxHeartbeats 2000000

structure Layout where
  rows : ℕ
  present : ℕ
  absent : ℕ
  deriving DecidableEq

def join (l r : Layout) : Layout :=
  ⟨l.rows+r.rows,splice (128*l.rows) l.present r.present,splice (128*l.rows) l.absent r.absent⟩

def layout : Cases → ℕ → ℕ → Layout
  | .stop,p,z => ⟨1,p,z⟩
  | .fork _ x yes no,p,z => join (layout yes (p ||| 2^x.val) z) (layout no p (z ||| 2^x.val))

private theorem low {j n : ℕ} (row : j<n) (a b : ℕ) (x : G) :
    readAt (splice (128*n) a b) j x=readAt a j x := by
  have small := ZMod.val_lt x
  exact splice_left (show position j x.val<128*n by unfold position;omega) a b

private theorem high (j n a b : ℕ) (x : G) :
    readAt (splice (128*n) a b) (n+j) x=readAt b j x := by
  change (splice (128*n) a b).testBit (position (n+j) x.val)=b.testBit (position j x.val)
  rw [show position (n+j) x.val=128*n+position j x.val by unfold position;omega,splice_right]

def Compatible (t : Layout) (j : ℕ) (A : Finset G) :=
  Known t.present j A ∧ ∀x∈A,readAt t.absent j x=false

theorem layout_pick (c : Cases) (p z : ℕ) (A : Finset G)
    (fixed : ∀x : G,p.testBit x.val=true → x∈A)
    (denied : ∀x∈A,z.testBit (x:G).val=false) :
    ∃j<(layout c p z).rows,Compatible (layout c p z) j A := by
  induction c generalizing p z with
  | stop =>
    refine ⟨0,Nat.zero_lt_one,?_,?_⟩
    · simpa only [Known,layout,readAt,sample,position,Nat.mul_zero,Nat.zero_add] using fixed
    · simpa only [layout,readAt,sample,position,Nat.mul_zero,Nat.zero_add] using denied
  | fork _ x yes no iy ino =>
    let left := layout yes (p ||| 2^x.val) z
    let right := layout no p (z ||| 2^x.val)
    change ∃j<(join left right).rows,Compatible (join left right) j A
    by_cases hx : x∈A
    · have fixed' (y : G) (h : (p ||| 2^x.val).testBit y.val=true) : y∈A := by
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
        rcases h with h|h
        · exact fixed y h
        · exact (ZMod.val_injective 101 h) ▸ hx
      obtain ⟨j,hj,hp,hn⟩ := iy _ _ fixed' denied
      change j<left.rows at hj
      refine ⟨j,by change j<left.rows+right.rows;omega,?_,?_⟩
      · intro y hy
        exact hp y (by simpa only [join,low hj] using hy)
      · intro y hy
        simpa only [join,low hj] using hn y hy
    · have denied' (y : G) (hy : y∈A) : (z ||| 2^x.val).testBit y.val=false := by
        have ne : x.val≠y.val:=fun h => hx ((ZMod.val_injective 101 h).symm ▸ hy)
        simp [Nat.testBit_or,ne,denied y hy]
      obtain ⟨j,hj,hp,hn⟩ := ino _ _ fixed denied'
      change j<right.rows at hj
      refine ⟨left.rows+j,by change left.rows+j<left.rows+right.rows;omega,?_,?_⟩
      · intro y hy
        exact hp y (by simpa only [join,high] using hy)
      · intro y hy
        simpa only [join,high] using hn y hy

/-- A decidable certificate can supply precomputed masks. Their equality
to the enumerated paths is checked once and used for every field test. -/
theorem tree_cap (c : Cases) (root banned : ℕ) (t : Layout) (s : Sheet) (cap : ℕ)
    (paths : layout c root banned=t) (covered : missing t.rows t.present t.absent s=0)
    (budget : outOfRange t.rows cap s=0)
    (separated : ∀r : G,r≠0 → collision t.rows t.present s r=0)
    (A : Finset G) (safe : Free A) (fixed : ∀x : G,root.testBit x.val=true → x∈A)
    (denied : ∀x∈A,banned.testBit (x:G).val=false) : A.card≤cap := by
  obtain ⟨j,hj,ok⟩:=layout_pick c root banned A fixed denied
  rw [paths] at hj ok
  exact sheet_bound hj ok.1 ok.2 safe covered budget separated

#print axioms tree_cap
end Erdos142Packed
