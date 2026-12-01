import MenuMarks

/-! A finite decision tree for the marks of the nine normalized candidates.
Each terminal proof gives a disjoint pair, an explicit triple, or a common
mark. All comparisons at the leaves are small closed kernel computations. -/
namespace ParallelTriples.Menus
open Finset
set_option maxHeartbeats 2000000

theorem alternatives (V : Finset ℕ) (subset : V ∈ candidates.powerset) :
    (∃ i ∈ V, ∃ j ∈ V, Disjoint (marks i) (marks j)) ∨ listed V ∨
      ∃ y ∈ marks 6, ∀ i ∈ V, y ∈ marks i := by
  have support (i : ℕ) (hi : i ∈ V) : i=6 ∨ i=8 ∨ i=9 ∨ i=12 ∨ i=16 ∨
      i=18 ∨ i=24 ∨ i=36 ∨ i=48 := by simpa [candidates] using mem_powerset.mp subset hi
  by_cases h9 : 9 ∈ V
  · by_cases h8 : 8 ∈ V
    · exact Or.inl ⟨8, h8, 9, h9, by decide⟩
    · by_cases h16 : 16 ∈ V
      · exact Or.inl ⟨9, h9, 16, h16, by decide⟩
      · by_cases h24 : 24 ∈ V
        · exact Or.inr (Or.inl (Or.inl ⟨h9, h24⟩))
        · by_cases h48 : 48 ∈ V
          · exact Or.inl ⟨9, h9, 48, h48, by decide⟩
          · refine Or.inr (Or.inr ⟨36, by decide, ?_⟩)
            intro i hi
            rcases support i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
  · by_cases h18 : 18 ∈ V
    · by_cases h8 : 8 ∈ V
      · exact Or.inl ⟨8, h8, 18, h18, by decide⟩
      · by_cases h16 : 16 ∈ V
        · exact Or.inl ⟨16, h16, 18, h18, by decide⟩
        · by_cases h24 : 24 ∈ V
          · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h18, h24⟩)))
          · by_cases h48 : 48 ∈ V
            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h18, h48⟩))))
            · refine Or.inr (Or.inr ⟨36, by decide, ?_⟩)
              intro i hi
              rcases support i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
    · by_cases h36 : 36 ∈ V
      · by_cases h8 : 8 ∈ V
        · exact Or.inl ⟨8, h8, 36, h36, by decide⟩
        · by_cases h16 : 16 ∈ V
          · exact Or.inl ⟨16, h16, 36, h36, by decide⟩
          · by_cases h24 : 24 ∈ V
            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h24, h36⟩)))))
            · by_cases h48 : 48 ∈ V
              · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h36, h48⟩)))))
              · refine Or.inr (Or.inr ⟨36, by decide, ?_⟩)
                intro i hi
                rcases support i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
      · refine Or.inr (Or.inr ⟨48, by decide, ?_⟩)
        intro i hi
        rcases support i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide

#print axioms alternatives
end ParallelTriples.Menus
