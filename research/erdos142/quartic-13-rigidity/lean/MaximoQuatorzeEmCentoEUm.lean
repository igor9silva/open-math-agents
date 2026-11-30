import ExemploDoQuartoTreze
import QuinzeQuartasPotencias
import CapacidadeQuatorzeP000
import CapacidadeQuatorzeP001
import CapacidadeQuatorzeP002
import CapacidadeQuatorzeP003
import CapacidadeQuatorzeP004
import CapacidadeQuatorzeP005
import CapacidadeQuatorzeP006
import CapacidadeQuatorzeP007
import CapacidadeQuatorzeP008
import CapacidadeQuatorzeP009
import CapacidadeQuatorzeP010
import CapacidadeQuatorzeP011
import CapacidadeQuatorzeP012
import CapacidadeQuatorzeP013
import CapacidadeQuatorzeP014
import CapacidadeQuatorzeP015
import CapacidadeQuatorzeP018
import CapacidadeQuatorzeP019
import CapacidadeQuatorzeP020
import CapacidadeQuatorzeP021
import CapacidadeQuatorzeP022
import CapacidadeQuatorzeP025
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
open Erdos142AffineMoments
private theorem byPage (p : Fin 128) (A : Finset G) (safe : Free A)
    (h : quarterWord A∈rows p.val) : A.card≤30 := by
  obtain ⟨p,hp⟩:=p
  change quarterWord A∈rows p at h
  interval_cases p
  · exact capPage0 A safe h
  · exact capPage1 A safe h
  · exact capPage2 A safe h
  · exact capPage3 A safe h
  · exact capPage4 A safe h
  · exact capPage5 A safe h
  · exact capPage6 A safe h
  · exact capPage7 A safe h
  · exact capPage8 A safe h
  · exact capPage9 A safe h
  · exact capPage10 A safe h
  · exact capPage11 A safe h
  · exact capPage12 A safe h
  · exact capPage13 A safe h
  · exact capPage14 A safe h
  · exact capPage15 A safe h
  · simp [rows] at h
  · simp [rows] at h
  · exact capPage18 A safe h
  · exact capPage19 A safe h
  · exact capPage20 A safe h
  · exact capPage21 A safe h
  · exact capPage22 A safe h
  · simp [rows] at h
  · simp [rows] at h
  · exact capPage25 A safe h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
  · simp [rows] at h
/-- At least fourteen nonzero fourth powers force a global maximum of thirty. -/
theorem dense_fourteen (A : Finset G) (safe : Free A) (many : 14≤(quarter∩A).card) : A.card≤30 := by
  obtain ⟨B,hsize,hfree,_,hq,hmin⟩:=normalize (k:=0) A rfl safe (Nat.zero_le _) many
  have hw:=inList rows catalogue B hfree hq hmin
  have bound:=word_bounded B
  have h:=byPage ⟨quarterWord B/2^18,by omega⟩ B hfree hw
  omega
theorem each_affine_overlap (A : Finset G) (safe : Free A) (large : 31≤A.card)
    (u v : G) (nz : u≠0) : load A quarter (u,v)≤13 := by
  rw [load_card A quarter u v nz]
  by_contra! big
  have h:=dense_fourteen (pull A u v nz) (free_pull A safe u v nz) (by omega)
  rw [pull,card_map] at h
  omega
theorem maximum_intersection_at_31 : IsGreatest
    {n : ℕ | ∃ A : Finset G,Free A ∧ A.card=31 ∧ (quarter∩A).card=n} 13 := by
  refine ⟨Erdos142SquareExamples.attainable_thirteen,?_⟩
  rintro _ ⟨A,hf,hs,rfl⟩
  by_contra! h
  have := dense_fourteen A hf (by omega)
  omega
theorem maximum_extension_at_14 : IsGreatest
    {n : ℕ | ∃ A : Finset G,Free A ∧ 14≤(quarter∩A).card ∧ A.card=n} 30 := by
  obtain ⟨A,hf,hq,hs⟩:=exact_global_extension_at_fifteen.1
  refine ⟨⟨A,hf,by omega,hs⟩,?_⟩
  rintro _ ⟨B,safe,many,rfl⟩
  exact dense_fourteen B safe many
#print axioms each_affine_overlap
#print axioms maximum_intersection_at_31
#print axioms maximum_extension_at_14
end Erdos142PackedCatalog
