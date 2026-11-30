import OrbitaDosQuinze
import Momentos101

/-! Affine coordinates for counting the distinguished quartic extremizers. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142Moments
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 4500000
set_option maxRecDepth 80000

abbrev moved (A : Finset K) (u v : K) := Erdos142Moments.image A u v
theorem affine_inj {u : K} (v : K) (nz : u≠0) : Function.Injective (fun x : K => u*x+v) :=
  fun _ _ eq => mul_left_cancel₀ nz (add_right_cancel eq)
theorem moved_size (A : Finset K) (u v : K) (nz : u≠0) :
    (moved A u v).card=A.card := card_image_of_injective _ (affine_inj v nz)
theorem moved_at_identity (A : Finset K) : moved A 1 0=A := by
  simp [moved,Erdos142Moments.image]
theorem moved_comp (A : Finset K) (r s u v : K) :
    moved (moved A r s) u v=moved A (u*r) (u*s+v) := by
  unfold moved Erdos142Moments.image
  rw [image_image]
  apply image_congr
  intro x _
  change u*(r*x+s)+v=u*r*x+(u*s+v)
  ring
theorem moved_inter (S T : Finset K) (u v : K) (nz : u≠0) :
    (moved S u v∩moved T u v).card=(S∩T).card := by
  unfold moved Erdos142Moments.image
  rw [←image_inter _ _ (affine_inj v nz),card_image_of_injective _ (affine_inj v nz)]
theorem moved_from_pull (A : Finset K) (u v : K) (nz : u≠0) :
    moved (pull A u v nz) u v=A := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp h
    exact (mem_pull _ _ _ _ _).mp hy
  · intro hx
    have inv : u*(u⁻¹*(x-v))+v=x := by simp [nz]
    exact mem_image.mpr ⟨u⁻¹*(x-v),(mem_pull _ _ _ _ _).mpr (inv.symm ▸ hx),inv⟩
theorem moved_as_pull (A : Finset K) (u v : K) (nz : u≠0) :
    moved A u v=pull A u⁻¹ (-(u⁻¹*v)) (inv_ne_zero nz) := by
  ext x
  rw [mem_pull]
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp h
    simpa [mul_add,←mul_assoc,nz] using hy
  · intro h
    exact mem_image.mpr ⟨_,h,by simp [mul_add,nz]⟩
theorem moved_free {A : Finset K} (safe : Free A) (u v : K) (nz : u≠0) : Free (moved A u v) := by
  rw [moved_as_pull _ _ _ nz];exact free_pull _ safe _ _ _
theorem overlap_pull (A S : Finset K) (u v : K) (nz : u≠0) :
    (moved S u v∩A).card=(S∩pull A u v nz).card := by
  have h:=moved_inter S (pull A u v nz) u v nz
  rwa [moved_from_pull] at h

theorem slopes_distinct {p q : K×K} (pn : p.1≠0) (qn : q.1≠0)
    (eq : moved denseExample p.1 p.2=moved denseExample q.1 q.2) : p=q := by
  have sameMoment (k : ℕ) : p.1^k*moment denseExample k=q.1^k*moment denseExample k := by
    rw [←moment_image denseExample p.1 p.2 pn,←moment_image denseExample q.1 q.2 qn]
    exact congrArg (fun A => moment A k) eq
  have s2:=mul_right_cancel₀ (by decide +kernel : moment denseExample 2≠0) (sameMoment 2)
  have s3:=mul_right_cancel₀ (by decide +kernel : moment denseExample 3≠0) (sameMoment 3)
  rw [show 3=2+1 by decide,pow_succ p.1 2,pow_succ q.1 2,s2] at s3
  have sameSlope:=mul_left_cancel₀ (pow_ne_zero 2 qn) s3
  have total (r : K×K) (n : r.1≠0) :
      (∑ x∈moved denseExample r.1 r.2,x) =
      r.1*(∑ x∈denseExample,x)+(denseExample.card:K)*r.2 := by
    rw [moved,Erdos142Moments.image,sum_image (fun _ _ _ _ h => affine_inj r.2 n h)]
    simp [sum_add_distrib,mul_sum,nsmul_eq_mul]
  have e:=congrArg (fun s : Finset K => ∑ x∈s,x) eq
  change (∑ x∈moved denseExample p.1 p.2,x)=(∑ x∈moved denseExample q.1 q.2,x) at e
  rw [total p pn,total q qn,sameSlope] at e
  exact Prod.ext sameSlope (mul_left_cancel₀ (by decide +kernel : (denseExample.card:K)≠0) (add_left_cancel e))

def affineThirties := (((univ : Finset K).erase 0) ×ˢ (univ : Finset K)).image
  (fun p : K×K => moved denseExample p.1 p.2)

theorem affine_count : affineThirties.card=10100 := by
  let dom : Finset (K×K) := ((univ : Finset K).erase 0) ×ˢ (univ : Finset K)
  have inj : Set.InjOn (fun p : K×K => moved denseExample p.1 p.2) (↑dom) := by
    intro p hp q hq eq
    exact slopes_distinct (by simpa [dom] using hp) (by simpa [dom] using hq) eq
  rw [affineThirties,card_image_of_injOn inj]
  simp [dom,card_erase_of_mem,ZMod.card]

#print axioms affine_count
end Erdos142QuarterAtlas
