import TransporteDaCapacidade

/-! The 12 prescribed residues have exactly 5,050 distinct affine images. -/
namespace Erdos142SecondCore
open Finset Erdos142Reduction Erdos142RootCopies
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def secondCore : Finset G := {1,-1,9,-9,16,-16,24,-24,26,-26,31,-31}
private def half : Finset G := univ.filter (fun u : G => 0<u.val ∧ u.val≤50)

private theorem nonzero : ∀ u∈half, u≠0 := by decide +kernel
private theorem sign : ∀ u∈half, ∀ s∈half, u≠-s := by decide +kernel

private theorem symmetries : ∀ u v : G, u≠0 → (∀ x∈secondCore, u*x+v∈secondCore) →
    (u=1 ∨ u= -1) ∧ v=0 := by decide +kernel

private theorem distinct : Set.InjOn (transform secondCore) (↑(half ×ˢ (univ : Finset G)) : Set (G × G)) := by
  rintro ⟨u,v⟩ hp ⟨s,w⟩ hq same
  have up := (mem_product.mp hp).1
  have sp := (mem_product.mp hq).1
  have hn := nonzero u up
  have sn := nonzero s sp
  let a := u/s
  let b := (v-w)/s
  have ar : a*s=u := div_mul_cancel₀ _ sn
  have br : b*s=v-w := div_mul_cancel₀ _ sn
  have fixes (x : G) (hx : x∈secondCore) : a*x+b∈secondCore := by
    have forward : u*x+v∈transform secondCore (u,v) := mem_image.mpr ⟨x,hx,rfl⟩
    rw [same] at forward
    obtain ⟨y,hy,eq⟩ := mem_image.mp forward
    change s*y+w=u*x+v at eq
    have id : a*x+b=y := mul_left_cancel₀ sn (by linear_combination x*ar+br-eq)
    rwa [id]
  obtain ⟨ha,hb⟩ := symmetries a b (div_ne_zero hn sn) fixes
  rw [hb,zero_mul] at br
  have vw : v=w := sub_eq_zero.mp br.symm
  rcases ha with pos|neg
  · rw [pos,one_mul] at ar
    exact Prod.ext ar.symm vw
  · rw [neg,neg_one_mul] at ar
    exact False.elim (sign u up s sp ar.symm)

def copies := (half ×ˢ (univ : Finset G)).image (transform secondCore)

theorem count : copies.card=5050 := by
  have h : half.card=50 := by decide +kernel
  rw [copies,card_image_of_injOn distinct,card_product,h]
  decide


theorem every_exact {m : ℕ} (h : IsGreatest (Erdos142CoreCapacity.feasible secondCore) m) :
    copies.card=5050 ∧ ∀ C∈copies,IsGreatest (Erdos142CoreCapacity.feasible C) m := by
  refine ⟨count,?_⟩
  intro C member
  obtain ⟨⟨u,v⟩,inDomain,rfl⟩ := mem_image.mp member
  exact Erdos142CoreCapacity.exact_image h u v (nonzero u (mem_product.mp inDomain).1)

#print axioms every_exact
end Erdos142SecondCore
