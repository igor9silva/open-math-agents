import OrbitasDosTrezeNucleos
import Representantes101
namespace Erdos142QuarticRigidity
open Finset Erdos142Reduction Erdos142Classes Erdos142SquareExamples Erdos142DenseHalves
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 220000
structure AffineWitness where
  seed : ℕ
  index : Fin 16
  u : G
  v : G
  deriving DecidableEq
private def transforms : List AffineWitness := [⟨0x2141c89169110ca0a0014736,6,78,62⟩,⟨0x2541c81169110c38a0014336,11,37,43⟩,⟨0x2e290409b381ce02443015002,15,67,71⟩,⟨0x3a110859d833818e480214002,14,29,34⟩,⟨0x5389942004131625413012162,12,4,83⟩,⟨0x6859100b091228090a9720047,12,24,47⟩,⟨0x82932e1981820812292914822,3,79,78⟩,⟨0x82b12e1981820812292914822,4,79,78⟩,⟨0xb45cb0094036084918920c006,12,54,32⟩,⟨0xec08b44b92140414011c1808a,15,94,23⟩,⟨0x12209b90d32380002026a009a3,9,58,64⟩,⟨0x1801db80320b89005026e14022,11,72,16⟩,⟨0x1b039b04d48944009a11444002,13,22,56⟩,⟨0x1cb402ced02180622102818422,14,83,15⟩]
def relevantIndices : Finset (Fin 16) := {3,4,6,9,11,12,13,14,15}
private theorem real : ∀ t∈transforms,t.u≠0 ∧ decoded t.seed=Erdos142Moments.image (representative t.index) t.u t.v := by decide +kernel
private theorem seed_to_transform : ∀ c∈seedCodes,∃t∈transforms,t.seed=c := by decide +kernel
private theorem transform_to_seed : ∀t∈transforms,t.seed∈seedCodes ∧ t.index∈relevantIndices := by decide +kernel
private theorem starts_of_index : ∀ i∈relevantIndices,∃t∈transforms,t.index=i := by decide +kernel
private theorem seedMembership : seedCodes=starts.flatMap solutions := by decide +kernel
private theorem dilation_of_image (s : G) (A : Finset G) (u v : G) :
    dilate s (Erdos142Moments.image A u v)=Erdos142Moments.image A (s*u) (s*v) := by
  unfold dilate Erdos142Moments.image
  rw [Finset.image_image]
  apply image_congr
  intro x _
  change s*(u*x+v)=(s*u)*x+s*v
  ring
theorem affine_form {A : Finset G} (mem : A∈rotatedFamily) :
    ∃ i∈relevantIndices,∃ u v : G,u≠0 ∧ A=Erdos142Moments.image (representative i) u v := by
  obtain ⟨w,hw,c,hc,h,rfl⟩ := (rotated_family_mem A).mp mem
  have seed : c∈seedCodes := seedMembership ▸ List.mem_flatMap.mpr ⟨w,hw,hc⟩
  obtain ⟨t,ht,rfl⟩:=seed_to_transform c seed
  obtain ⟨nz,eq⟩:=real t ht
  refine ⟨t.index,(transform_to_seed t ht).2,(16:G)^h.val*t.u,(16:G)^h.val*t.v,
    mul_ne_zero (pow_ne_zero _ (by decide)) nz,?_⟩
  rw [eq,dilation_of_image]
theorem exactly_nine_affine_types (i : Fin 16) :
    (∃ A∈rotatedFamily,∃ u v : G,u≠0 ∧ A=Erdos142Moments.image (representative i) u v) ↔ i∈relevantIndices := by
  constructor
  · rintro ⟨A,ha,u,v,nz,eq⟩
    obtain ⟨j,hj,s,t,ns,eqj⟩:=affine_form ha
    have ij:=independent nz ns (eq.symm.trans eqj)
    rwa [ij]
  · intro hi
    obtain ⟨t,ht,rfl⟩:=starts_of_index i hi
    obtain ⟨nz,eq⟩:=real t ht
    refine ⟨decoded t.seed,?_,t.u,t.v,nz,eq⟩
    obtain ⟨w,hw,hc⟩:=List.mem_flatMap.mp (seedMembership ▸ (transform_to_seed t ht).1)
    apply (rotated_family_mem _).mpr
    refine ⟨w,hw,t.seed,hc,0,?_⟩
    simp [dilate]
theorem number_of_types : relevantIndices.card=9 := by decide +kernel
#print axioms affine_form
#print axioms exactly_nine_affine_types
#print axioms number_of_types
end Erdos142QuarticRigidity
