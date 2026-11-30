import OrbitasDosTrezeNucleos
import MinimoPorDilatacao101
import ExcecoesDaCobertura101

namespace Erdos142QuarticRigidity
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction Erdos142SquareExamples
open Erdos142Streaming
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem rotated_size {A : Finset G} (mem : A∈rotatedFamily) : A.card=31 := by
  obtain ⟨w,hw,c,hc,h,rfl⟩:=(rotated_family_mem A).mp mem
  have sz : ∀ v∈starts,∀ u∈solutions v,(decoded u).card=31 := by decide +kernel
  have nz : (16:G)^h.val≠0 := pow_ne_zero _ (by decide)
  rw [dilation_size nz,sz _ hw _ hc]

theorem dense_characterization (acc : Ledger 30 0) (verified : covers acc otherRequired=true)
    (A : Finset G) : (Free A ∧ 31≤A.card ∧ 13≤(quarter∩A).card) ↔ A∈rotatedFamily := by
  constructor
  · rintro ⟨safe,large,dense⟩
    obtain ⟨j,least⟩:=least_physical_turn A
    let B:=turned A j
    have sf : Free B := free_pull A safe _ _ _
    have sz : B.card=A.card := card_map _
    have hq : (quarter∩B).card=(quarter∩A).card := turned_overlap A j
    have member := canonical_is_selected acc verified sf (by omega) (by omega) least
    have code : quarterWord B∈starts := member
    have sub : core (quarterWord B)⊆B := by rw [core_word];exact inter_subset_right
    have nz : (16:G)^j.val≠0 := pow_ne_zero _ (by decide)
    apply (all_rotated_extensions A).mp
    refine ⟨safe,large,quarterWord B,code,j,?_⟩
    have eq : A=dilate ((16:G)^j.val) B := recover_dilation nz rfl
    conv_rhs => rw [eq]
    exact image_subset_image sub
  · intro mem
    obtain ⟨safe,large,w,hw,h,sub⟩:=(all_rotated_extensions A).mpr mem
    have facts : ∀v∈starts,core v⊆quarter ∧ (core v).card=13 := by decide +kernel
    have stable : ∀j : Fin 25,dilate ((16:G)^j.val) quarter=quarter := by decide +kernel
    have inside : dilate ((16:G)^h.val) (core w) ⊆ quarter := by
      rw [←stable h]
      exact image_subset_image (facts w hw).1
    have nz : (16:G)^h.val≠0 := pow_ne_zero _ (by decide)
    have count:=card_le_card (inter_subset_inter (Subset.rfl : quarter⊆quarter) sub)
    rw [inter_eq_right.mpr inside,dilation_size nz,(facts w hw).2] at count
    exact ⟨safe,large,count⟩

theorem count_all_dense_if_covered (acc : Ledger 30 0) (verified : covers acc otherRequired=true) :
    ∃ F : Finset (Finset G),F.card=350 ∧
      ∀ A,A∈F ↔ Free A ∧ 31≤A.card ∧ 13≤(quarter∩A).card :=
  ⟨rotatedFamily,cardinal_rotated_family,fun A => (dense_characterization acc verified A).symm⟩

#print axioms rotated_size
#print axioms count_all_dense_if_covered
end Erdos142QuarticRigidity
