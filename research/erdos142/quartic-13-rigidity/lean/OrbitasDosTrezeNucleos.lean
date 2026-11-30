import ClassificacaoDosTrezeNucleos
import TabelaDasDilatacoesTreze
import RotacaoFisicaDasSeisFormas

namespace Erdos142QuarticRigidity
open Finset Erdos142Reduction Erdos142SquareExamples Erdos142DenseHalves Erdos142QuarterAtlas
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def hasSelectedCore (A : Finset G) :=
  ∃ w∈starts,∃ h : Fin 25,dilate ((16:G)^h.val) (core w)⊆A

theorem dilation_size {u : G} (nz : u≠0) (S : Finset G) : (dilate u S).card=S.card :=
  card_image_of_injective _ (fun _ _ eq => mul_left_cancel₀ nz eq)

theorem rotated_family_mem (A : Finset G) :
    A∈rotatedFamily ↔ ∃ w∈starts,∃ c∈solutions w,∃ h : Fin 25,A=dilate ((16:G)^h.val) (decoded c) := by
  have seeds : seedCodes=starts.flatMap solutions := by decide +kernel
  change A∈orbitCodes.toFinset.image decoded ↔ _
  rw [←assembleOrbitCodes,seeds]
  constructor
  · intro member
    obtain ⟨u,hu,rfl⟩:=mem_image.mp member
    obtain ⟨c,hc,hh⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hu)
    obtain ⟨w,hw,code⟩:=List.mem_flatMap.mp hc
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hh
    exact ⟨w,hw,c,code,⟨j,List.mem_range.mp hj⟩,decoded_dilation j c⟩
  · rintro ⟨w,hw,c,hc,h,rfl⟩
    refine mem_image.mpr ⟨dilatedWord h.val c,List.mem_toFinset.mpr ?_,decoded_dilation _ _⟩
    exact List.mem_flatMap.mpr ⟨c,List.mem_flatMap.mpr ⟨w,hw,hc⟩,
      List.mem_map.mpr ⟨h.val,List.mem_range.mpr h.isLt,rfl⟩⟩

/-- Precisely 350 labelled sets of size at least 31 contain a selected
core up to rotation inside the fixed fourth-power subgroup. -/
theorem all_rotated_extensions (A : Finset G) :
    (Free A ∧ 31≤A.card ∧ hasSelectedCore A) ↔ A∈rotatedFamily := by
  rw [rotated_family_mem]
  constructor
  · rintro ⟨safe,large,w,hw,h,sub⟩
    let u := (16:G)^h.val
    have nz : u≠0 := pow_ne_zero _ (by decide)
    let B := pull A u 0 nz
    have inside : core w⊆B := by
      intro x hx
      apply (mem_pull _ _ _ _ _).mpr
      simpa only [add_zero] using sub (mem_image_of_mem (u*·) hx)
    have size : B.card=A.card := card_map _
    obtain ⟨c,hc,eq⟩:=(classify hw B).mp ⟨free_pull A safe _ _ _,inside,by omega⟩
    exact ⟨w,hw,c,hc,h,recover_dilation nz eq⟩
  · rintro ⟨w,hw,c,hc,h,rfl⟩
    obtain ⟨safe,sub,large⟩:=(classify hw (decoded c)).mpr ⟨c,hc,rfl⟩
    have nz : (16:G)^h.val≠0 := pow_ne_zero _ (by decide)
    refine ⟨free_dilate nz safe,?_,w,hw,h,Finset.image_subset_image sub⟩
    rwa [dilation_size nz]

theorem count_rotated_extensions :
    ∃ F : Finset (Finset G),F.card=350 ∧
      ∀ A,A∈F ↔ Free A ∧ 31≤A.card ∧ hasSelectedCore A :=
  ⟨rotatedFamily,cardinal_rotated_family,fun A => (all_rotated_extensions A).symm⟩

#print axioms count_rotated_extensions
end Erdos142QuarticRigidity
