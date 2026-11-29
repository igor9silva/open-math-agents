import Centros31
import Representantes101

/-! Normalize an arbitrary nonempty collection of opposite pairs. This extends the
six-pair normalization in Reducao101 and records the affine map back to the input. -/
namespace Erdos142Classification
open Erdos142Reduction Erdos142Moments Erdos142Classes Erdos142Centres31
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def radius (x : G) : ℕ := min x.val (-x).val

private theorem radius_spec : ∀ x : G, x ≠ 0 →
    1 ≤ radius x ∧ radius x ≤ 50 ∧ ((radius x : G) = x ∨ (radius x : G) = -x) := by
  decide +kernel

private theorem equal_radii : ∀ x y : G, radius x = radius y → x = y ∨ x = -y := by
  decide +kernel

/-- Send the common midpoint to zero and one marked pair to ±1. -/
theorem normalize {A : Finset G} (good : Free A) {t : ℕ} (positive : 0<t)
    {z : G} (many : t ≤ pairCount A z) :
    ∃ B : Finset G, ∃ s c : G, s≠0 ∧ image B s c=A ∧ B.card=A.card ∧
      Free B ∧ 1 ∈ radii B ∧ t ≤ (radii B).card := by
  let c : G := 51*z
  have center : c+c=z := by
    rw [←two_mul,show c=51*z by rfl,←mul_assoc,show (2:G)*51=1 by decide,one_mul]
  let pairs := (A.offDiag.filter (fun p => p.1+p.2=z)).filter (fun p => p.1.val<p.2.val)
  change t ≤ pairs.card at many
  have data {p : G × G} (hp : p ∈ pairs) :
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ p.1+p.2=c+c ∧ p.1.val<p.2.val := by
    obtain ⟨h,ord⟩ := Finset.mem_filter.mp hp
    obtain ⟨both,tot⟩ := Finset.mem_filter.mp h
    obtain ⟨h1,h2,ne⟩ := Finset.mem_offDiag.mp both
    exact ⟨h1,h2,ne,tot.trans center.symm,ord⟩
  have off {p : G × G} (hp : p ∈ pairs) : p.1 ≠ c := by
    obtain ⟨_,_,ne,tot,_⟩ := data hp
    intro h
    apply ne
    linear_combination 2*h - tot
  obtain ⟨p₀,h₀⟩ := Finset.card_pos.mp (show 0 < pairs.card by omega)
  let s := p₀.1 - c
  have hs : s ≠ 0 := sub_ne_zero.mpr (off h₀)
  let e : G ≃ G := (Equiv.mulLeft₀ s hs).trans (Equiv.addLeft c)
  have image (y : G) : e y = c+s*y := rfl
  have back (x : G) : c+s*e.symm x = x := (image _).symm.trans (e.apply_symm_apply x)
  let B := A.map e.symm.toEmbedding
  have member (x : G) : x ∈ B ↔ c+s*x ∈ A := Finset.mem_map_equiv
  have preimage {x : G} (hx : x ∈ A) : e.symm x ∈ B := (member _).mpr ((back x).symm ▸ hx)
  have reflected {p : G × G} (hp : p ∈ pairs) : e.symm p.2 = -e.symm p.1 := by
    apply e.injective
    rw [e.apply_symm_apply,image]
    linear_combination (data hp).2.2.2.1 + back p.1
  have first_nonzero {p : G × G} (hp : p ∈ pairs) : e.symm p.1 ≠ 0 := by
    intro eq
    have eq' := back p.1
    rw [eq,mul_zero,add_zero] at eq'
    exact off hp eq'.symm
  have onRadii {p : G × G} (hp : p ∈ pairs) : radius (e.symm p.1) ∈ radii B := by
    obtain ⟨lo,hi,one⟩ := radius_spec _ (first_nonzero hp)
    have left := preimage (data hp).1
    have right := preimage (data hp).2.1
    rw [reflected hp] at right
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,?_⟩
    rcases one with eq | eq
    · rw [eq]
      exact ⟨left,right⟩
    · rw [eq,neg_neg]
      exact ⟨right,left⟩
  have injection : Set.InjOn (fun p : G × G => radius (e.symm p.1)) pairs := by
    intro p hp q hq eq
    obtain ⟨_,_,_,psum,po⟩ := data hp
    obtain ⟨_,_,_,qsum,qo⟩ := data hq
    rcases equal_radii _ _ eq with same | opposite
    · have l := e.symm.injective same
      exact Prod.ext l (by linear_combination psum-qsum-l)
    · rw [← reflected hq] at opposite
      have l := e.symm.injective opposite
      have r : p.2=q.1 := by linear_combination psum-qsum-l
      rw [l,r] at po
      omega
  refine ⟨B,s,c,hs,?_,Finset.card_map _,?_,?_,
    many.trans (Finset.card_le_card_of_injOn _ (fun _ hp => onRadii hp) injection)⟩
  · ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [add_comm c] using (member y).mp hy
    · intro hx
      exact Finset.mem_image.mpr ⟨e.symm x,preimage hx,(add_comm _ _).trans (back x)⟩
  · intro a d nd run
    apply good (c+s*a) (s*d) (mul_ne_zero hs nd)
    obtain ⟨h0,h1,h2,h3⟩ := run
    refine ⟨(member _).mp h0,?_,?_,?_⟩
    · convert (member _).mp h1 using 1
      ring
    · convert (member _).mp h2 using 1
      ring
    · convert (member _).mp h3 using 1
      ring
  · have one : e.symm p₀.1 = 1 := by
      apply e.injective
      rw [e.apply_symm_apply,image,mul_one]
      dsimp [s]
      ring
    simpa only [one,show radius (1:G)=1 by decide] using onRadii h₀

theorem image_image (A : Finset G) (a b s c : G) :
    image (image A a b) s c=image A (s*a) (s*b+c) := by
  unfold image
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  change s*(a*x+b)+c=(s*a)*x+(s*b+c)
  ring

/-- The only input from the external exhaustive search is completeness on these normalized sets. -/
theorem classification_of_normalized (complete : ∀ B : Finset G, B.card=31 → Free B →
    1 ∈ radii B → 5 ≤ (radii B).card →
    ∃ i : Fin 16, ∃ a b : G, a≠0 ∧ B=image (representative i) a b)
    {A : Finset G} (size : A.card=31) (good : Free A) :
    ∃ i : Fin 16, ∃ u v : G, u≠0 ∧ A=image (representative i) u v := by
  obtain ⟨z,hz⟩ := five_pairs A size
  obtain ⟨B,s,c,nz,original,sz,free,one,five⟩ := normalize good (by decide : 0<5) hz
  obtain ⟨i,a,b,ha,eq⟩ := complete B (sz.trans size) free one five
  exact ⟨i,s*a,s*b+c,mul_ne_zero nz ha,by rw [←original,eq,image_image]⟩

#print axioms normalize
#print axioms classification_of_normalized
end Erdos142Classification
