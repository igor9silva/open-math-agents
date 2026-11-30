import FlorestaDeBlocos101
import ExemplosEmPalavras101

/-! At an exceptional terminal node, its listed set is already forced.
If every outside point completes a progression, it has no free extension. -/
namespace Erdos142Packed
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142SquareExamples
open Erdos142QuarterForest (Forest)
open Erdos142ParallelColors (unionWords union_bit)

def tagsMask (tags : List (ℕ × ℕ)) :=
  unionWords (fun q => 2^(position q.1 0)) tags

def saturatedWord (w : ℕ) := ∀ x : G,
  x∈decoded w ∨ readAt (singleWord 1 w) 0 x=true

instance (w : ℕ) : Decidable (saturatedWord w) := by unfold saturatedWord;infer_instance

theorem forcedMaximal {A : Finset G} {w : ℕ} (safe : Free A)
    (inside : decoded w ⊆ A) (closed : saturatedWord w) : A=decoded w := by
  apply Finset.Subset.antisymm _ inside
  intro x hx
  rcases closed x with done|hit
  · exact done
  · have known : Known w 0 A := by
      intro y hy
      apply inside
      simpa [decoded,readAt,sample,position] using hy
    have off := single_absent (n:=1) (by decide) safe known hx
    simp [off] at hit

private theorem rowTag {tags : List (ℕ × ℕ)} {n j mode : ℕ} (row : j<n)
    (off : readAt mode j 0=false)
    (complete : (mode ||| tagsMask tags) &&& fence n 1=fence n 1) :
    ∃ w,(j,w)∈tags := by
  have one : (fence n 1).testBit (position j 0)=true :=
    (fence_at n 1 j 0 (by decide) row (by decide)).trans (by decide)
  change mode.testBit (position j 0)=false at off
  have bit := congrArg (fun w : ℕ => w.testBit (position j 0)) complete
  simp only [Nat.testBit_and,Nat.testBit_or,one,off,Bool.false_or,Bool.and_true] at bit
  obtain ⟨⟨i,w⟩,mem,digit⟩ := (union_bit _ _ _).mp bit
  change (2^position i 0 : ℕ).testBit (position j 0)=true at digit
  have eq : position i 0=position j 0 := by
    simpa [Nat.testBit_two_pow] using digit
  have ij : i=j := by unfold position at eq;omega
  exact ⟨w,ij ▸ mem⟩

/-- Every compatible large set agrees with a tagged completion at its leaf. -/
theorem classifiedForest {f : Forest} {t : Layout} {mode cap : ℕ} {s : Sheet}
    {tags : List (ℕ × ℕ)} (paths : forestLayout f=t) (flat : spin t.rows mode 1=mode)
    (colors : sheetChecks t.rows t.present t.absent mode cap s)
    (complete : (mode ||| tagsMask tags) &&& fence t.rows 1=fence t.rows 1)
    (forced : ∀ q∈tags,∀ x : G,x∈decoded q.2 → readAt t.present q.1 x=true)
    (closed : ∀ q∈tags,saturatedWord q.2)
    (A : Finset G) (safe : Free A) (word : f.Has (quarterWord A)) (large : cap<A.card) :
    ∃ q∈tags,A=decoded q.2 := by
  obtain ⟨j,hj,known,excluded⟩:=forest_pick f A word
  rw [paths] at hj known excluded
  cases side : readAt mode j 0 with
  | true =>
    have active (x : G) (_ : x∈(univ:Finset G)) : readAt mode j x=true :=
      (constant_block hj flat x).trans side
    have bound : A.card≤cap := by
      simpa using scoped_bound hj known excluded safe active colors.1 colors.2.1 colors.2.2
    omega
  | false =>
    obtain ⟨w,hw⟩:=rowTag hj side complete
    exact ⟨(j,w),hw,forcedMaximal safe (fun x hx => known x (forced (j,w) hw x hx)) (closed _ hw)⟩

#print axioms forcedMaximal
#print axioms classifiedForest
end Erdos142Packed
