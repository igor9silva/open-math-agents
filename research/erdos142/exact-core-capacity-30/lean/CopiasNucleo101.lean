import RaizSeis101

/-! How many different twelve-point cores does the certified branching test cover? -/
namespace Erdos142RootCopies
open Finset Erdos142Reduction Erdos142RootCertificate
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def transform (C : Finset G) (p : G × G) := C.image (fun x : G => p.1*x+p.2)

/-- An extension bound transfers to all invertible affine copies of the forced set. -/
theorem transfer {C : Finset G} {bound : ℕ}
    (proof : ∀ B, Free B → C⊆B → B.card≤bound)
    {A : Finset G} (good : Free A) (u v : G) (nz : u≠0) (inside : transform C (u,v) ⊆ A) :
    A.card≤bound := by
  let e : G ≃ G := (Equiv.mulLeft₀ u nz).trans (Equiv.addRight v)
  let B := A.map e.symm.toEmbedding
  have member (x : G) : x∈B ↔ u*x+v∈A := Finset.mem_map_equiv
  have has : C⊆B := fun x hx => (member x).mpr (inside (mem_image.mpr ⟨x,hx,rfl⟩))
  have free : Free B := by
    rintro a d hd ⟨a0,a1,a2,a3⟩
    apply good (u*a+v) (u*d) (mul_ne_zero nz hd)
    refine ⟨(member _).mp a0,?_,?_,?_⟩
    · convert (member _).mp a1 using 1; ring
    · convert (member _).mp a2 using 1; ring
    · convert (member _).mp a3 using 1; ring
  simpa [B] using proof B free has

private def half : Finset G := univ.filter (fun u : G => 0<u.val ∧ u.val≤50)

private theorem nonzero : ∀ u∈half, u≠0 := by decide +kernel
private theorem sign : ∀ u∈half, ∀ s∈half, u≠-s := by decide +kernel

private theorem symmetries : ∀ u v : G, u≠0 → (∀ x∈core, u*x+v∈core) →
    (u=1 ∨ u= -1) ∧ v=0 := by decide +kernel

private theorem distinct : Set.InjOn (transform core) (↑(half ×ˢ (univ : Finset G)) : Set (G × G)) := by
  rintro ⟨u,v⟩ hp ⟨s,w⟩ hq same
  have up := (mem_product.mp hp).1
  have sp := (mem_product.mp hq).1
  have hn := nonzero u up
  have sn := nonzero s sp
  let a := u/s
  let b := (v-w)/s
  have ar : a*s=u := div_mul_cancel₀ _ sn
  have br : b*s=v-w := div_mul_cancel₀ _ sn
  have fixes (x : G) (hx : x∈core) : a*x+b∈core := by
    have forward : u*x+v∈transform core (u,v) := mem_image.mpr ⟨x,hx,rfl⟩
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

def copies := (half ×ˢ (univ : Finset G)).image (transform core)

theorem count : copies.card=5050 := by
  have h : half.card=50 := by decide +kernel
  rw [copies,card_image_of_injOn distinct,card_product,h]
  decide

theorem all_copies {A : Finset G} (good : Free A) {C : Finset G}
    (generated : C∈copies) (contained : C⊆A) : A.card≤31 := by
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp generated
  exact transfer (fun _ => upper) good u v (nonzero _ (mem_product.mp hu).1) contained

#print axioms count
#print axioms all_copies
end Erdos142RootCopies
