import ClassificacaoApenasNosMaximos101

/-! The sizes of the subsets of R which determine R in an affine-invariant
family depend only on its orbit. This covers both the sixteen exhibited
classes and every free set with at least 31 elements. -/
namespace Erdos142DefiningSets
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142ClassOrbits Erdos142AffineNormal
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

def definingSizesIn (P : Finset G → Prop) (R : Finset G) : Set ℕ :=
  {n | ∃ K : Finset G, K.card = n ∧ K ⊆ R ∧
    ∀ A : Finset G, P A → K ⊆ A → A = R}

private theorem transport_sizes {P : Finset G → Prop}
    (closed : ∀ {A B : Finset G}, A ∈ orbitOf B → P B → P A)
    {R S : Finset G} (related : S ∈ orbitOf R) :
    definingSizesIn P R ⊆ definingSizesIn P S := by
  obtain ⟨u, v, nz, rfl⟩ := (in_orbit (A := R) (B := S)).mp related
  rintro n ⟨K, size, within, singles⟩
  refine ⟨moved K u v, (moved_size K u v nz).trans size, image_subset_image within, ?_⟩
  intro A admissible contains
  have back : K ⊆ pull A u v nz := by
    intro x hx
    exact (mem_pull _ _ _ _ _).mpr (contains (mem_image.mpr ⟨x, hx, rfl⟩))
  have equal := singles _ (closed (pull_in_orbit A u v nz) admissible) back
  calc
    A = moved (pull A u v nz) u v := (moved_from_pull A u v nz).symm
    _ = moved R u v := congrArg (fun T => moved T u v) equal

theorem defining_sizes_affine {P : Finset G → Prop}
    (closed : ∀ {A B : Finset G}, A ∈ orbitOf B → P B → P A)
    {R S : Finset G} (related : S ∈ orbitOf R) :
    definingSizesIn P S = definingSizesIn P R :=
  Set.Subset.antisymm (transport_sizes closed (orbit_symm related)) (transport_sizes closed related)

def knownSizes := definingSizesIn (fun A => A ∈ family univ)
def definingSizes := definingSizesIn (fun A => Free A ∧ 31 ≤ A.card)

theorem known_sizes_affine {R S : Finset G} (related : S ∈ orbitOf R) :
    knownSizes S = knownSizes R :=
  defining_sizes_affine (fun transform mem => transport_family mem transform) related

theorem global_sizes_affine {R S : Finset G} (related : S ∈ orbitOf R) :
    definingSizes S = definingSizes R := by
  apply defining_sizes_affine (P := fun A => Free A ∧ 31 ≤ A.card) _ related
  intro A B transform facts
  obtain ⟨u, v, nz, rfl⟩ := in_orbit.mp transform
  exact ⟨moved_free facts.1 _ _ nz, (moved_size _ _ _ nz).symm ▸ facts.2⟩

#print axioms defining_sizes_affine
#print axioms global_sizes_affine
end Erdos142DefiningSets
