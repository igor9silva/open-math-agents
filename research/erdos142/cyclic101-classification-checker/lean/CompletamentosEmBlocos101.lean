import FlorestaDeBlocos101
import ExemplosEmPalavras101
import FamiliaFechada101

/-! A single decision forest may certify three types of terminal nodes:
an upper bound on the whole set, an upper bound on its square points,
or equality with an explicitly identified affine image. -/
namespace Erdos142ClassifiedForest
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142Packed Erdos142QuarterForest Erdos142ParallelColors
open Erdos142SquareExamples Erdos142Classes Erdos142ClassOrbits
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

structure Tag where
  row : ℕ
  word : ℕ
  model : Fin 16
  slope : G
  shift : G

def marked (ts : List Tag) : ℕ :=
  unionWords (fun t => (2^101-1) <<< (128*t.row)) ts

private theorem marked_at {ts : List Tag} {j : ℕ} {x : G}
    (h : readAt (marked ts) j x = true) : ∃ t∈ts,t.row=j := by
  obtain ⟨t,ht,bit⟩ := (union_bit _ _ _).mp h
  change ((2^101-1 : ℕ) <<< (128*t.row)).testBit (128*j+x.val)=true at bit
  simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq] at bit
  have small := ZMod.val_lt x
  exact ⟨t,ht,by omega⟩

/-- Each tag identifies an affine model and shows that the path forces
all its points. Saturation excludes every possible proper free extension. -/
def correctTag (t : Layout) (q : Tag) : Prop :=
  q.row<t.rows ∧ q.word &&& (t.present >>> (128*q.row))=q.word ∧
  q.slope≠0 ∧
  Erdos142Moments.image (representative q.model) q.slope q.shift=decoded q.word

instance (t : Layout) (q : Tag) : Decidable (correctTag t q) := by
  unfold correctTag
  infer_instance

def outcome (m k : ℕ) (A : Finset G) : Prop :=
  A.card ≤ m ∨ (half ∩ A).card ≤ k ∨ A ∈ family univ

theorem classified {f : Forest} {t : Layout} {mode m k : ℕ} {wide narrow : Sheet}
    {ts : List Tag} (paths : forestLayout f=t) (invariant : spin t.rows mode 1=mode)
    (whole : sheetChecks t.rows t.present (t.absent ||| marked ts) mode m wide)
    (square : sheetChecks t.rows t.present (t.absent ||| marked ts) (squareScope t.rows mode) k narrow)
    (certs : ∀q∈ts,correctTag t q)
    (A : Finset G) (safe : Free A) (word : f.Has (quarterWord A)) : outcome m k A := by
  obtain ⟨j,row,pos,neg⟩ := forest_pick f A word
  rw [paths] at row pos neg
  by_cases tagExists : ∃q∈ts,q.row=j
  · obtain ⟨q,mem,rfl⟩ := tagExists
    obtain ⟨_,fixed,nz,affine⟩ := certs q mem
    have inside : decoded q.word ⊆ A := by
      intro x hx
      have bit : q.word.testBit x.val=true := (mem_filter.mp hx).2
      have on := subset_bit fixed bit
      apply pos
      simpa only [readAt,sample,position,Nat.testBit_shiftRight] using on
    have model : decoded q.word ∈ family univ := by
      apply mem_family.mpr
      exact ⟨q.model,mem_univ _,q.slope,q.shift,nz,affine⟩
    have eq := Erdos142ClosedFamily.saturated model safe inside
    exact Or.inr (Or.inr (eq ▸ model))
  · have absent (x : G) (mem : x∈A) : readAt (t.absent ||| marked ts) j x=false := by
      have off : readAt (marked ts) j x=false :=
        Bool.eq_false_iff.mpr (fun h => tagExists (marked_at h))
      have eq := Nat.testBit_or t.absent (marked ts) (position j x.val)
      change readAt (t.absent ||| marked ts) j x =
        (readAt t.absent j x || readAt (marked ts) j x) at eq
      rw [eq,neg x mem,off]
      rfl
    exact (two_caps row pos absent safe invariant whole square).elim Or.inl (Or.inr ∘ Or.inl)

#print axioms classified
end Erdos142ClassifiedForest
