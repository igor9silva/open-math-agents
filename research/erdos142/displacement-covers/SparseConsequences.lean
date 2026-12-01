import SparseHost
import PerfectLift

namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The only finite-geometric input is a perfect difference set in the stated cyclic group. -/
theorem from_perfect {v : ℕ} [NeZero v] {P : Finset (ZMod v)}
    (present : P.Nonempty) (perfect : Perfect P) :
    ∃ B : Finset ℕ, Free B ∧ B.card≤192*P.card ∧ (∀ j∈B, j≤5022*v+2470) ∧
      ∀ d<31*v, ∃ s∈({1,3,4} : Finset ℕ), ∃ x, row B s x ∧ row B s (x+d) := by
  obtain ⟨safe,size,short,covers⟩ := lift_properties present perfect
  obtain ⟨B,hB,n,w,has⟩ := sparse_host safe (fun j hj => (short j hj).le) covers
  exact ⟨B,hB,by omega,fun j hj => by have := w j hj;omega,fun d hd => has d (by omega)⟩

private def plane4 : Finset (ZMod 21) := {0,1,4,14,16}
private theorem plane4_perfect : Perfect plane4 := by unfold Perfect; simp only [ExistsUnique]; decide +kernel

theorem sample_650 : ∃ B : Finset ℕ, Free B ∧ B.card≤960 ∧ (∀ j∈B, j≤107932) ∧
    ∀ d ≤ 650, ∃ s∈({1,3,4} : Finset ℕ), ∃ x, row B s x ∧ row B s (x+d) := by
  have p := from_perfect (P:=plane4) (by decide : plane4.Nonempty) plane4_perfect
  obtain ⟨B,hB,n,w,has⟩ := p
  have size : plane4.card=5 := by decide
  exact ⟨B,hB,by omega,w,fun d hd => has d (by omega)⟩

/-- Each displacement is the difference of two sites. -/
theorem area_lower {B : Finset ℕ} {Q : ℕ} (covered : ∀ d∈Icc 1 Q, ∃ x∈B,x+d∈B) :
    Q ≤ B.card*B.card := by
  let ds := (B ×ˢ B).image fun t => t.2-t.1
  have sub : Icc 1 Q ⊆ ds := by
    intro d hd
    obtain ⟨x,hx,hy⟩ := covered _ hd
    exact mem_image.mpr ⟨(x,x+d),mem_product.mpr ⟨hx,hy⟩,by simp⟩
  have cap := (card_le_card sub).trans (show ds.card ≤ (B ×ˢ B).card from card_image_le)
  simpa [Nat.card_Icc] using cap

#print axioms from_perfect
#print axioms sample_650
#print axioms area_lower
end ParallelTriples.Patterns
