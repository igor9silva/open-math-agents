import MetadeDensaModulo101
import Mathlib.Tactic.FieldSimp

/-! If an affine quartic coset contains exactly one site, multiplication by
a unique fourth power normalizes the exceptional site. This removes the
factor of 25 without requiring any stabilizer assumption on the whole set. -/
namespace Erdos142SingleQuarticSite
open Finset Erdos142DenseHalves
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

abbrev Q : Finset K := dilate 8 quarter
private theorem units : ∀r : K,r∈quarter → r≠0 ∧ r⁻¹∈quarter ∧ dilate r Q=Q := by decide +kernel

private theorem scales {x : K} (hx : x∈Q) :
    ∃!r : K,r∈quarter ∧ r*x=8 := by
  obtain ⟨h,hh,rfl⟩:=mem_image.mp hx
  obtain ⟨nh,ih,_⟩:=units h hh
  have nz : (8:K)*h≠0 := mul_ne_zero (by decide) nh
  have normalize : h⁻¹*(8*h)=8 := by field_simp
  refine ⟨h⁻¹,⟨ih,normalize⟩,?_⟩
  rintro r ⟨_,arrives⟩
  exact mul_right_cancel₀ nz (arrives.trans normalize.symm)

theorem equivariant (r : K) (hr : r∈quarter) (A : Finset K) :
    Q∩dilate r A=dilate r (Q∩A) := by
  have inject : Function.Injective (fun x:K=>r*x) := (Equiv.mulLeft₀ r (units r hr).1).injective
  have both : dilate r (Q∩A)=dilate r Q∩dilate r A := image_inter _ _ inject
  rw [both,(units r hr).2.2]

theorem unique_frame (A : Finset K) (single : (Q∩A).card=1) :
    ∃!r : K,r∈quarter ∧ Q∩dilate r A={8} := by
  obtain ⟨x,hx⟩:=card_eq_one.mp single
  have on : x∈Q∩A := by rw [hx]; exact mem_singleton_self _
  obtain ⟨r,⟨group,target⟩,unique⟩:=scales (mem_inter.mp on).1
  have image (s:K) (hs:s∈quarter) : Q∩dilate s A={s*x} := by
    rw [equivariant s hs,hx]
    exact image_singleton _ _
  refine ⟨r,⟨group,by rw [image r group,target]⟩,?_⟩
  rintro s ⟨member,hit⟩
  apply unique s
  refine ⟨member,?_⟩
  exact singleton_inj.mp ((image s member).symm.trans hit)

theorem distinct_copies {A : Finset K} (normalized : Q∩A={8}) :
    Set.InjOn (fun r : K => dilate r A) (↑quarter : Set K) := by
  intro r hr s hs same
  have images : Q∩dilate r A=Q∩dilate s A := congrArg (Q∩·) same
  rw [equivariant r hr,equivariant s hs,normalized] at images
  change ({(r*8:K)} : Finset K) = {s*8} at images
  exact mul_right_cancel₀ (by decide : (8:K)≠0) (singleton_inj.mp images)

#print axioms unique_frame
#print axioms distinct_copies
end Erdos142SingleQuarticSite
