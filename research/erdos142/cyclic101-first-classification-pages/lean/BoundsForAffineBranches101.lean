import RepresentanteAfimDeMaiorIntersecao

/-! Bounds on a normalized completion from both present and available sites. -/
namespace Erdos142AffineBranches
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142AffineNormal

set_option maxRecDepth 10000

section Occupancy
variable {α : Type*} [DecidableEq α]

def lower (S P U : Finset α) (n : ℕ) := max (S ∩ P).card (n - (U \ S).card)
def upper (S P U : Finset α) (n : ℕ) := min (S ∩ U).card (n - (P \ S).card)

theorem occupancy_bounds (S : Finset α) {P B U : Finset α}
    (present : P ⊆ B) (available : B ⊆ U) :
    lower S P U B.card ≤ (S ∩ B).card ∧ (S ∩ B).card ≤ upper S P U B.card := by
  have inP := card_le_card (inter_subset_inter_left (s := S) present)
  have inU := card_le_card (inter_subset_inter_left (s := S) available)
  have outP := card_le_card (sdiff_subset_sdiff_left (u := S) present)
  have outU := card_le_card (sdiff_subset_sdiff_left (u := S) available)
  have total := card_inter_add_card_sdiff B S
  rw [inter_comm B S] at total
  exact ⟨max_le inP (by omega), le_min inU (by omega)⟩

end Occupancy

/-- Every completion in canonical coordinates must survive every competing affine frame. -/
theorem competing_frame {P B U : Finset G} (best : Canonical B)
    (present : P ⊆ B) (available : B ⊆ U) (u v : G) (nz : u ≠ 0) :
    26 * lower half (moved P u v) (moved U u v) B.card +
      lower quarter (moved P u v) (moved U u v) B.card ≤
    26 * min (upper half P U B.card) (2 * upper quarter P U B.card) +
      upper quarter P U B.card := by
  have movedP : moved P u v ⊆ moved B u v := image_subset_image present
  have movedU : moved B u v ⊆ moved U u v := image_subset_image available
  have q := (occupancy_bounds half movedP movedU).1
  have h := (occupancy_bounds quarter movedP movedU).1
  rw [moved_size B u v nz] at q h
  have capQ := (occupancy_bounds half present available).2
  have capH := (occupancy_bounds quarter present available).2
  have split := denser_quarter best
  have member : moved B u v ∈ orbitOf B := in_orbit.mpr ⟨u,v,nz,rfl⟩
  have order := (best (moved B u v) member).1
  simp only [score, qCount, hCount] at order split
  omega

#print axioms occupancy_bounds
#print axioms competing_frame
end Erdos142AffineBranches
