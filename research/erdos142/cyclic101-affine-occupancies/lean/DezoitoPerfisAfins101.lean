import CatalogoDezoitoPerfis101
import QuatroBlocosDeVinteECinco101

/-! The same affine frame produces a class of at least eleven points or a
sorted occupancy vector in the explicit eighteen-entry catalogue. -/
namespace Erdos142FourClasses
open Finset Erdos142DenseHalves Erdos142AffineMoments Erdos142ProfileCatalog

theorem eighteen_profiles (D : Partition) (A : Finset K) (size : A.card=31) :
    ∃ u v : K, ∃ nz : u≠0, let B:=pull A u v nz
      let a:=(D.b₀∩B).card; let b:=(D.b₁∩B).card
      let c:=(D.b₂∩B).card; let d:=(D.b₃∩B).card
      11≤a ∨ 11≤b ∨ 11≤c ∨ 11≤d ∨ [a,b,c,d].insertionSort (·≤·)∈catalog := by
  obtain ⟨u,v,nz,gap⟩ := affine_deficit D A size
  refine ⟨u,v,nz,?_⟩
  dsimp only
  by_cases ha : 11≤(D.b₀∩pull A u v nz).card
  · exact Or.inl ha
  by_cases hb : 11≤(D.b₁∩pull A u v nz).card
  · exact Or.inr (Or.inl hb)
  by_cases hc : 11≤(D.b₂∩pull A u v nz).card
  · exact Or.inr (Or.inr (Or.inl hc))
  by_cases hd : 11≤(D.b₃∩pull A u v nz).card
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  have n := partition_total D (pull A u v nz) ((card_map _).trans size)
  exact Or.inr (Or.inr (Or.inr (Or.inr
    (lookup _ _ _ _ (by omega) (by omega) (by omega) (by omega) n gap))))

#print axioms eighteen_profiles
end Erdos142FourClasses
