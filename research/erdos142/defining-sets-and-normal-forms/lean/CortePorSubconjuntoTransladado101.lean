import RepresentanteAfimDeMaiorIntersecao

/-! A partial branch of the search must respect the largest square occupancy
even after changing affine coordinates. Its quartic count breaks square ties. -/
namespace Erdos142AffineNormal
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
set_option maxRecDepth 80000

theorem partial_counts {B P : Finset G} (best : Canonical B) (chosen : P⊆B)
    (u v : G) (nz : u≠0) :
    qCount (moved P u v)≤qCount B ∧
    (qCount (moved P u v)=qCount B → hCount (moved P u v)≤hCount B) := by
  have included : moved P u v⊆moved B u v := image_subset_image chosen
  have q : qCount (moved P u v)≤qCount (moved B u v) :=
    card_le_card (inter_subset_inter_left included)
  have h : hCount (moved P u v)≤hCount (moved B u v) :=
    card_le_card (inter_subset_inter_left included)
  have max_:=best_counts best (in_orbit.mpr ⟨u,v,nz,rfl⟩)
  exact ⟨q.trans max_.1,fun eq => h.trans (max_.2 (by omega))⟩

theorem partial_square_cap {B P : Finset G} (best : Canonical B) (chosen : P⊆B)
    (u v : G) (nz : u≠0) : qCount (moved P u v)≤2*hCount B :=
  (partial_counts best chosen u v nz).1.trans (denser_quarter best)

#print axioms partial_counts
#print axioms partial_square_cap
end Erdos142AffineNormal
