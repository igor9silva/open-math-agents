import SeisRepresentantesDistintos
import SeisFormasDoQuarto
import CapacidadeQ1829327
import CapacidadeQ3353535
import CapacidadeQ3930521
import CapacidadeQ5603123
import CapacidadeQ5733171
import CapacidadeQ6711159
namespace Erdos142QuarterAtlas
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142AffineMoments
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

theorem dense_quarter_le_thirty (A : Finset K) (safe : Free A) (heavy : 15≤(quarter∩A).card) :
    A.card≤30 := by
  obtain ⟨m,hm,B,bc,bf,core_⟩:=every_heavy_quarter A safe heavy
  simp only [masks15,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · have bound:=CapacidadeQ1829327.upper bf core_;omega
  · have bound:=CapacidadeQ3353535.upper bf core_;omega
  · have bound:=CapacidadeQ3930521.upper bf core_;omega
  · have bound:=CapacidadeQ5603123.upper bf core_;omega
  · have bound:=CapacidadeQ5733171.upper bf core_;omega
  · have bound:=CapacidadeQ6711159.upper bf core_;omega

theorem unique_core_at_thirty (A : Finset K) (safe : Free A) (heavy : 15≤(quarter∩A).card)
    (large : 30≤A.card) : ∃ B : Finset K,B.card=A.card ∧ Free B ∧ core 5603123⊆B := by
  obtain ⟨m,hm,B,bc,bf,core_⟩:=every_heavy_quarter A safe heavy
  simp only [masks15,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · have bound:=CapacidadeQ1829327.upper bf core_;omega
  · have bound:=CapacidadeQ3353535.upper bf core_;omega
  · have bound:=CapacidadeQ3930521.upper bf core_;omega
  · exact ⟨B,bc,bf,core_⟩
  · have bound:=CapacidadeQ5733171.upper bf core_;omega
  · have bound:=CapacidadeQ6711159.upper bf core_;omega

theorem exact_global_extension_at_fifteen : IsGreatest
    {n : ℕ | ∃ A : Finset K,Free A ∧ 15≤(quarter∩A).card ∧ A.card=n} 30 := by
  constructor
  · obtain ⟨A,sub,f,sz⟩:=CapacidadeQ5603123.exact_capacity.1
    have contained : core 5603123⊆quarter := by decide +kernel
    have size : (core 5603123).card=15 := by decide +kernel
    have count:=card_le_card (subset_inter contained sub)
    exact ⟨A,f,by omega,sz⟩
  · rintro _ ⟨A,safe,many,rfl⟩;exact dense_quarter_le_thirty A safe many

theorem every_affine_quarter_of_large (A : Finset K) (safe : Free A) (large : 31≤A.card)
    (u v : K) (nz : u≠0) : load A quarter (u,v)≤14 := by
  rw [load_card A quarter u v nz]
  by_contra! big
  have h:=dense_quarter_le_thirty (pull A u v nz) (free_pull A safe u v nz) (by omega)
  rw [pull,card_map] at h
  omega

#print axioms unique_core_at_thirty
#print axioms exact_global_extension_at_fifteen
#print axioms every_affine_quarter_of_large
end Erdos142QuarterAtlas
