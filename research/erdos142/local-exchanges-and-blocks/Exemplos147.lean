import Trocas147

/-! # Concrete witnesses for local exchanges and finite lower bounds

Every witness is checked against the catalogue's own definition.
The boolean test for general intervals covers every possible positive step.
-/
namespace Erdos142Examples
open Erdos142Local

def Change (r k : ℕ) : Prop :=
  ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 147 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
    (seed \ T).card = r ∧ (T \ seed).card = k

private theorem change_of_mask (r k b : ℕ) (safeB : safe b = true)
    (counts : (seed \ members b).card = r ∧ (members b \ seed).card = k) : Change r k :=
  ⟨_, Finset.filter_subset _ _, safe_sound _ safeB, counts⟩

theorem change_11_9 : Change 11 9 :=
  change_of_mask _ _ 208681373030881094348124044227780292809723320 (by decide +kernel) (by decide +kernel)

theorem change_12_10 : Change 12 10 :=
  change_of_mask _ _ 219135634614280410588133299294207499793767542 (by decide +kernel) (by decide +kernel)

theorem change_13_11 : Change 13 11 :=
  change_of_mask _ _ 307124444977746589921448234990418187084072302 (by decide +kernel) (by decide +kernel)

theorem change_14_12 : Change 14 12 :=
  change_of_mask _ _ 307772087724895864954744981013811931277133166 (by decide +kernel) (by decide +kernel)

/-- The reflection about 74 has the original size and omits 32 old sites. -/
theorem reflected_neighbour : ∃ T : Finset ℕ, T = seed.image (148 - ·) ∧
    T ⊆ Finset.Icc 1 147 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 60 ∧
    (seed \ T).card = 32 := by
  exact ⟨members 322492719958601961677605408062017882161552242, by decide +kernel, Finset.filter_subset _ _,
    safe_sound _ (by decide +kernel), by decide +kernel⟩

private def boundedMembers (N b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => b.testBit x)

private def boundedSafe (N b : ℕ) : Bool :=
  (List.range N).all (fun i => starts b (i+1) == 0)

private theorem bounds_sound (N mask : ℕ) (hs : boundedSafe N mask = true) :
    ((boundedMembers N mask : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  rintro t hsub ⟨a, d, hc, ht⟩
  have hm (i : ℕ) (hi : i < 4) : a + i*d ∈ boundedMembers N mask := by
    apply hsub
    rw [ht]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  by_cases hd : d = 0
  · subst d
    have heq : t = {a} := by
      ext z
      rw [ht]
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by decide, by simp⟩
    simpa [heq] using hc.ge
  · have h₀ := Finset.mem_filter.mp (hm 0 (by decide))
    have h₁ := Finset.mem_filter.mp (hm 1 (by decide))
    have h₂ := Finset.mem_filter.mp (hm 2 (by decide))
    have h₃ := Finset.mem_filter.mp (hm 3 (by decide))
    have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp h₀.1).1
    have he := (Finset.mem_Icc.mp h₃.1).2
    have hindex : d-1 ∈ List.range N := List.mem_range.mpr (by omega)
    have hz := List.all_eq_true.mp hs (d-1) hindex
    have hz' : starts mask d = 0 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hz
    have hb : (starts mask d).testBit a = true := by
      simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      exact ⟨⟨⟨by simpa using h₀.2, by simpa [Nat.add_comm] using h₁.2⟩,
          by simpa [Nat.add_comm] using h₂.2⟩, by simpa [Nat.add_comm] using h₃.2⟩
    simp [hz'] at hb

private theorem lower_of_mask (N k b : ℕ) (hs : boundedSafe N b = true)
    (hc : (boundedMembers N b).card = k) : k ≤ Set.IsAPOfLengthFree.maxCard 4 N := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro s ⟨A,ha,_,rfl⟩
    exact Finset.card_le_card ha
  · exact ⟨boundedMembers N b, Finset.filter_subset _ _, bounds_sound N b hs, hc⟩

/-- Explicit 61-point example. Its positive differences are checked directly. -/
theorem lower_61 : 61 ≤ Set.IsAPOfLengthFree.maxCard 4 151 :=
  lower_of_mask _ _ 4085966810044066132563489060926778456610319958 (by decide +kernel) (by decide +kernel)

#print axioms change_11_9
#print axioms change_12_10
#print axioms change_13_11
#print axioms change_14_12
#print axioms reflected_neighbour
#print axioms lower_61
end Erdos142Examples
