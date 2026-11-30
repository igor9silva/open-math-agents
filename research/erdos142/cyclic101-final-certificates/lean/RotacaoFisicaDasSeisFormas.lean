import SeisFormasDoQuarto
/-! Retain the actual multiplicative change of coordinates in the six-core
reduction, for statements about the whole orbit of an extremizer. -/
namespace Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Finset
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2300000

theorem physical_rotation (A : Finset K) (safe : Free A) (heavy : 15≤(quarter∩A).card) :
    ∃ m∈masks15,∃ h : Fin 25,core m⊆pull A ((16:K)^h.val) 0 (pow_ne_zero _ (by decide)) := by
  obtain ⟨w,hw,word⟩:=classified (k:=20) (b:=5) (by decide) [true] (by decide) _
    rotation_facts.1 all_six_rows A safe (by change 16≤(quarter∩A).card+1;omega)
  obtain ⟨m,hm,holds⟩:=List.mem_flatMap.mp hw
  obtain ⟨h,hh,rfl⟩:=List.mem_map.mp holds
  let shift : Fin 25:=⟨h,List.mem_range.mp hh⟩
  refine ⟨m,hm,shift,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨below,bit⟩:=mem_filter.mp hi
  let site : Fin 25:=⟨i,mem_range.mp below⟩
  have rotated:=rotation_facts.2.2 m hm shift site
  have location:=word ((i+h)%25) (Nat.mod_lt _ (by decide))
  change (rotate25 m h).testBit ((i+h)%25)=m.testBit i at rotated
  rw [rotated,bit] at location
  rw [mem_pull,add_zero,←rotation_facts.2.1 shift site]
  exact of_decide_eq_true location.symm

theorem recover_dilation {A B : Finset K} {u : K} (nz : u≠0) (form : pull A u 0 nz=B) :
    A=dilate u B := by
  ext x
  constructor
  · intro hx
    have reverse : u*(u⁻¹*x)=x := by rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul]
    apply mem_image.mpr
    refine ⟨u⁻¹*x,?_,reverse⟩
    rw [←form,mem_pull,add_zero,reverse]
    exact hx
  · intro hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rw [←form,mem_pull,add_zero] at hy;exact hy

theorem free_dilate {A : Finset K} {u : K} (nz : u≠0) (safe : Free A) : Free (dilate u A) := by
  have eq : dilate u A=pull A u⁻¹ 0 (inv_ne_zero nz) := by
    ext x
    rw [mem_pull,add_zero]
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      simpa [←mul_assoc,nz] using hy
    · intro h
      exact mem_image.mpr ⟨u⁻¹*x,h,by rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul]⟩
  rw [eq];exact free_pull A safe _ _ _

#print axioms physical_rotation
#print axioms recover_dilation
end Erdos142QuarterAtlas
