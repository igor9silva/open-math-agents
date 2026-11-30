import NoveTestemunhasDeDensidade101
import Orbitas101

/-! Identify the nine normalized placements with members of the published sixteen orbits. -/
namespace Erdos142NineQuarticRecords
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142SquareExamples Erdos142Classes Erdos142ClassOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private def modelData : Array (Fin 16) := #[15, 2, 0, 14, 11, 15, 11, 2, 1]
private def model (i : Fin 9) := modelData[i.val]?.getD 0
private def unitData : Array (K) := #[64, 29, 89, 5, 31, 60, 34, 17, 66]
private def unit (i : Fin 9) := unitData[i.val]?.getD 0
private def offsetData : Array (K) := #[44, 56, 99, 28, 72, 95, 1, 13, 73]
private def offset (i : Fin 9) := offsetData[i.val]?.getD 0

private theorem affineModels : ∀i : Fin 9, unit i≠0 ∧
    Erdos142Moments.image (representative (model i)) (unit i) (offset i)=decoded (word i) := by
  decide +kernel

theorem known (A : Finset K) (hit : member A) : A∈family univ := by
  obtain ⟨i,rfl⟩ := hit
  obtain ⟨nz,eq⟩ := affineModels i
  exact mem_family.mpr ⟨model i,mem_univ _,unit i,offset i,nz,eq⟩

theorem all_free (A : Finset K) (hit : member A) : Free A ∧ A.card=31 := by
  obtain ⟨i,_,u,v,nz,rfl⟩ := mem_family.mp (known A hit)
  obtain ⟨card,safe⟩ := preserves (Erdos142Classes.free i) (u,v) nz
  exact ⟨safe,card.trans (size i)⟩

#print axioms known
#print axioms all_free
end Erdos142NineQuarticRecords
