import StepMenus

/-! Classify the inclusion-minimal finite positive step menus.
A common forbidden displacement can be tested using integral multiples
1, 2, 3, 4, 6 and 8. Normalizing at the least step leaves nine candidates. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns ParallelTriples.TwoRows
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def factors : Finset ℕ := {1,2,3,4,6,8}
def marks (s : ℕ) : Finset ℕ := factors.image (fun i => i*s)

theorem mem_marks {s t : ℕ} : t ∈ marks s ↔
    t=s ∨ t=2*s ∨ t=3*s ∨ t=4*s ∨ t=6*s ∨ t=8*s := by
  simp [marks, factors]

/-- Odd common marks double to even common marks. -/
theorem legal_iff_no_common {S : Finset ℕ} (pos : ∀ s ∈ S, 0 < s) :
    legal S ↔ ¬ ∃ y : ℕ, 0 < y ∧ ∀ s ∈ S, y ∈ marks s := by
  constructor
  · intro good
    rintro ⟨y, hy, common⟩
    by_cases even : y%2=0
    · obtain ⟨s, hs, sp, safe⟩ := good (y/2) (by omega)
      have forbidden := mem_marks.mp (common s hs)
      have ok := (local_criterion sp).mp safe
      unfold resonant at ok
      omega
    · obtain ⟨s, hs, sp, safe⟩ := good y hy
      have forbidden := mem_marks.mp (common s hs)
      have ok := (local_criterion sp).mp safe
      unfold resonant at ok
      omega
  · intro no d hd
    by_contra! h
    apply no
    refine ⟨2*d, by omega, ?_⟩
    intro s hs
    have r : resonant s d := by
      by_contra nr
      exact h s hs (pos s hs) ((local_criterion (pos s hs)).mpr nr)
    apply mem_marks.mpr
    unfold resonant at r
    omega

theorem scale_marks {a v s : ℕ} (ha : 0 < a) :
    a*v ∈ marks (a*s) ↔ v ∈ marks s := by
  change (a*v ∈ factors.image (fun i => i*(a*s))) ↔ v ∈ factors.image (fun i => i*s)
  constructor
  · intro hv
    obtain ⟨c, hc, eq⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨c, hc, Nat.eq_of_mul_eq_mul_left ha
      (show a*(c*s) = a*v from (by rw [mul_left_comm]; exact eq))⟩
  · intro hv
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨c, hc, mul_left_comm _ _ _⟩

def candidates : Finset ℕ := {6,8,9,12,16,18,24,36,48}

theorem normalize {a s y : ℕ} (order : a ≤ s) (a0 : 0<a)
    (x : y ∈ marks a) (z : y ∈ marks s) : ∃ i ∈ candidates, a*i = 6*s := by
  have ha := mem_marks.mp x
  have hs := mem_marks.mp z
  rcases ha with h|h|h|h|h|h <;> rcases hs with z|z|z|z|z|z <;> first
    | exact ⟨6, by decide, by omega⟩
    | exact ⟨8, by decide, by omega⟩
    | exact ⟨9, by decide, by omega⟩
    | exact ⟨12, by decide, by omega⟩
    | exact ⟨16, by decide, by omega⟩
    | exact ⟨18, by decide, by omega⟩
    | exact ⟨24, by decide, by omega⟩
    | exact ⟨36, by decide, by omega⟩
    | exact ⟨48, by decide, by omega⟩

def listed (V : Finset ℕ) : Prop :=
  (9 ∈ V ∧ 24 ∈ V) ∨ (18 ∈ V ∧ 24 ∈ V) ∨ (18 ∈ V ∧ 48 ∈ V) ∨
    (24 ∈ V ∧ 36 ∈ V) ∨ (36 ∈ V ∧ 48 ∈ V)

instance (V : Finset ℕ) : Decidable (listed V) := by unfold listed; infer_instance


#print axioms legal_iff_no_common
#print axioms normalize
end ParallelTriples.Menus
