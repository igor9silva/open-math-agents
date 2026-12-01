import MinimalMenus

/-! The exact colliding ratios for a pair of steps, and the irreducibility
of each of the five primitive triples. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns

theorem pair_overlap {a b : ℕ} (a0 : 0 < a) (ab : a ≤ b) :
    ¬ Disjoint (marks a) (marks b) ↔
      b=a ∨ 3*b=4*a ∨ 2*b=3*a ∨ b=2*a ∨ 3*b=8*a ∨
      b=3*a ∨ b=4*a ∨ b=6*a ∨ b=8*a := by
  constructor
  · intro nonempty
    obtain ⟨y, ha, hb⟩ := not_disjoint_iff.mp nonempty
    obtain ⟨i, hi, eq⟩ := normalize ab a0 ha hb
    simp [candidates] at hi
    rcases hi with h|h|h|h|h|h|h|h|h <;> subst i <;> omega
  · intro ratio
    apply not_disjoint_iff.mpr
    rcases ratio with h|h|h|h|h|h|h|h|h
    all_goals first
      | exact ⟨a, mem_marks.mpr (by omega), mem_marks.mpr (by omega)⟩
      | exact ⟨2*a, mem_marks.mpr (by omega), mem_marks.mpr (by omega)⟩
      | exact ⟨3*a, mem_marks.mpr (by omega), mem_marks.mpr (by omega)⟩
      | exact ⟨4*a, mem_marks.mpr (by omega), mem_marks.mpr (by omega)⟩
      | exact ⟨6*a, mem_marks.mpr (by omega), mem_marks.mpr (by omega)⟩
      | exact ⟨8*a, mem_marks.mpr (by omega), mem_marks.mpr (by omega)⟩

def prototypes : Finset (Finset ℕ) := {{2,3,8},{1,3,4},{1,3,8},{1,4,6},{1,6,8}}

/-- Every pair in each prototype has a displacement forbidden for both steps. -/
theorem pairs_in_prototypes : ∀ P ∈ prototypes, ∀ a ∈ P, ∀ b ∈ P,
    ∃ y ∈ marks a, y ∈ marks b := by decide +kernel

theorem no_pair_in_dilate {P : Finset ℕ} (hp : P ∈ prototypes) {k : ℕ} (hk : 0<k)
    {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) : ¬ Disjoint (marks (k*a)) (marks (k*b)) := by
  obtain ⟨y, ya, yb⟩ := pairs_in_prototypes P hp a ha b hb
  exact not_disjoint_iff.mpr ⟨k*y, (scale_marks hk).mpr ya, (scale_marks hk).mpr yb⟩

#print axioms pair_overlap
#print axioms no_pair_in_dilate
end ParallelTriples.Menus
