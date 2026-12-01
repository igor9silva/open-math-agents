import SixteenRemaining101

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos142NewPages
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SplitTrees Erdos142ClassifiedForest Erdos142SquareExamples
open Erdos142ClassOrbits Erdos142Classes Erdos142FourPages Erdos142AffineNormal

def normalizedAt (p : ℕ) (A : Finset G) : Prop :=
  Free A ∧ 31 ≤ A.card ∧ 18 ≤ (half ∩ A).card ∧ 9 ≤ (quarter ∩ A).card ∧
  (∀ i : Fin 25, quarterWord A ≤ rotate25 (quarterWord A) i.val) ∧ quarterWord A / 2^18 = p

theorem member_properties {A : Finset G} (h : A ∈ family univ) : A.card = 31 ∧ Free A := by
  obtain ⟨i, _, u, v, nz, rfl⟩ := mem_family.mp h
  obtain ⟨card, safe⟩ := preserves (free i) (u,v) nz
  exact ⟨card.trans (size i), safe⟩

theorem exact_at {p : ℕ} {models : Finset (Finset G)} (g : Page (Result 30 17 models) p)
    (cover : required9 p &&& g.mask = required9 p)
    (sound : ∀ A ∈ models, normalizedAt p A) (A : Finset G) :
    normalizedAt p A ↔ A ∈ models := by
  constructor
  · rintro ⟨freeA, large, dense, quartic, rot, loc⟩
    have needed := in_required9 A freeA quartic rot
    rw [loc] at needed
    have outcomeA := g.holds A freeA loc (Erdos142ParallelColors.subset_bit cover needed)
    rcases outcomeA with small | sparse | listed
    · omega
    · omega
    · exact listed
  · exact sound A

theorem lift_result {models : Finset (Finset G)} (known : models ⊆ family univ)
    (A : Finset G) (h : Result 30 17 models A) : outcome 30 17 A :=
  h.elim Or.inl (fun tail => Or.inr (tail.imp_right (fun member => known member)))

#print axioms exact_at
end Erdos142NewPages
