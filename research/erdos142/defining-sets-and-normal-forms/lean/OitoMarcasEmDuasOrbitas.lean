import TamanhosDefinidoresAfins101
import OitoMarcasNaClasse05
import OitoMarcasNaClasse07

/-! The two chosen orbits contain 20,200 distinct labelled sets. Each has
defining number eight when tested against the full family of sixteen orbits. -/
namespace Erdos142DefiningSets
open Finset Erdos142Reduction Erdos142ClassOrbits Erdos142AffineNormal
open Erdos142QuarterAtlas Erdos142Classes
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

def twoOrbits : Finset (Finset G) := family {5, 7}

theorem two_orbit_card : twoOrbits.card = 20200 := by
  rw [twoOrbits, card_family]
  decide

private theorem least_five : IsLeast (knownSizes (representative 5)) 8 := by
  refine ⟨⟨OitoMarcasNaClasse05.eightClues.toFinset, OitoMarcasNaClasse05.eight_sites.1,
    OitoMarcasNaClasse05.eight_sites.2, OitoMarcasNaClasse05.eight_determine_among_known⟩, ?_⟩
  rintro n ⟨K, rfl, within, determines⟩
  exact OitoMarcasNaClasse05.minimum_in_family K within determines

private theorem least_seven : IsLeast (knownSizes (representative 7)) 8 := by
  refine ⟨⟨OitoMarcasNaClasse07.eightClues.toFinset, OitoMarcasNaClasse07.eight_sites.1,
    OitoMarcasNaClasse07.eight_sites.2, OitoMarcasNaClasse07.eight_determine_among_known⟩, ?_⟩
  rintro n ⟨K, rfl, within, determines⟩
  exact OitoMarcasNaClasse07.minimum_in_family K within determines

theorem lift_from_two {P : Finset G → Prop}
    (invariant : ∀ {R S : Finset G}, S ∈ orbitOf R → P R → P S)
    (five : P (representative 5)) (seven : P (representative 7))
    {A : Finset G} (member : A ∈ twoOrbits) : P A := by
  obtain ⟨i, hi, u, v, nz, eq⟩ := mem_family.mp member
  have related : A ∈ orbitOf (representative i) := in_orbit.mpr ⟨u, v, nz, eq⟩
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact invariant related five
  · exact invariant related seven

theorem least_eight {R : Finset G} (member : R ∈ twoOrbits) : IsLeast (knownSizes R) 8 := by
  apply lift_from_two (P := fun S => IsLeast (knownSizes S) 8) _ least_five least_seven member
  intro A B related h
  rwa [known_sizes_affine related]

theorem large_sizes_subset_known (R : Finset G) : definingSizes R ⊆ knownSizes R := by
  rintro n ⟨K, num, within, unique⟩
  refine ⟨K, num, within, ?_⟩
  intro A known contains
  obtain ⟨i, _, u, v, nz, rfl⟩ := mem_family.mp known
  apply unique _ ⟨moved_free (free i) _ _ nz, ?_⟩ contains
  rw [moved_size _ _ _ nz, size]

theorem least_eight_lower_global {R : Finset G} (member : R ∈ twoOrbits) :
    ∀ n ∈ definingSizes R, 8 ≤ n :=
  fun _ hn => (least_eight member).2 (large_sizes_subset_known R hn)

#print axioms two_orbit_card
#print axioms least_eight
#print axioms least_eight_lower_global
end Erdos142DefiningSets
