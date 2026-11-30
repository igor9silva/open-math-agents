import MetadeDensaModulo101

/-! An affine copy of any 25-point template in the 101-element field
meets a 31-point set in at most five or at least eleven points. -/
namespace Erdos142TemplateRange
open Finset Erdos142AffineMoments Erdos142DenseHalves
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- The two complementary windows cannot have the simultaneous upper
bounds 10 and 25. The strict numerical gap in the moment inequality is 1500. -/
theorem five_or_eleven (A S : Finset K) (sizeA : A.card = 31) (sizeS : S.card = 25) :
    ∃ u v : K, ∃ nz : u ≠ 0,
      (S ∩ pull A u v nz).card ≤ 5 ∨ 11 ≤ (S ∩ pull A u v nz).card := by
  let T := univ \ S
  have sep : Disjoint S T := disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp ht).2 hs)
  have joined : S ∪ T = univ := by
    ext x
    simp [T]
  have sizeT : T.card = 76 := by
    have h := card_union_of_disjoint sep
    rw [joined, card_univ, ZMod.card, sizeS] at h
    omega
  by_contra! bounded
  have capS (u v : K) (nz : u ≠ 0) : load A S (u,v) ≤ 10 := by
    rw [load_card _ _ _ _ nz]
    have h := (bounded u v nz).2
    omega
  have capT (u v : K) (nz : u ≠ 0) : load A T (u,v) ≤ 25 := by
    have add : load A (S ∪ T) (u,v) = load A S (u,v) + load A T (u,v) := by
      simp only [load, sum_union sep]
    rw [joined, load_card _ _ _ _ nz, univ_inter, show (pull A u v nz).card = A.card from card_map _, sizeA,
      load_card A S u v nz] at add
    have h := (bounded u v nz).1
    omega
  have h := two_windows A S T sep 10 25 capS capT
  norm_num [sizeA, sizeS, sizeT, ZMod.card] at h

#print axioms five_or_eleven
end Erdos142TemplateRange
