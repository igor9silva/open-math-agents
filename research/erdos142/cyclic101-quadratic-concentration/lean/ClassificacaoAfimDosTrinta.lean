import TodasAsCopiasAfins
import QuartoDistinguidoDeTrinta

namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves Erdos142Reduction
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2500000
set_option maxRecDepth 75000

theorem unique_quarter_of_affine_extremizer {A : Finset K} (mem : A∈affineThirties) :
    ∃! T : Finset K,(∃ r s : K,r≠0 ∧ moved quarter r s=T) ∧ 13≤(T∩A).card := by
  obtain ⟨u,v,nz,rfl⟩:=affine_family_mem.mp mem
  refine ⟨moved quarter u v,⟨⟨u,v,nz,rfl⟩,?_⟩,?_⟩
  · rw [moved_inter _ _ _ _ nz,dense_size.2];decide
  · rintro _ ⟨⟨r,s,nr,rfl⟩,many⟩
    let a:=u⁻¹*r
    let b:=u⁻¹*(s-v)
    have na : a≠0 := mul_ne_zero (inv_ne_zero nz) nr
    have undo : moved (moved quarter a b) u v=moved quarter r s := by
      rw [moved_comp];simp [a,b,nz]
    rw [←undo,moved_inter _ _ _ _ nz] at many
    have base:=unique_dense_template a b na many
    change moved quarter a b=quarter at base
    rw [←undo,base]

#print axioms unique_quarter_of_affine_extremizer
end Erdos142QuarterAtlas
