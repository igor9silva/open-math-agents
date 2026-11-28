import Centros101
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.LinearCombination

/-!
# Reduction to the six-pair extension search

Every counterexample to the upper bound of 31 contains a 32-set which, after
an affine change of coordinates, contains ±1 and at least six of the pairs
±i with 1 ≤ i ≤ 50. The final finite decision remains an explicit hypothesis.
-/
namespace Erdos142Reduction

abbrev G := ZMod 101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def Free (A : Finset G) : Prop :=
  ∀ a d : G, d ≠ 0 → ¬(a ∈ A ∧ a+d ∈ A ∧ a+2*d ∈ A ∧ a+3*d ∈ A)

def radii (B : Finset G) : Finset ℕ :=
  (Finset.Icc 1 50).filter (fun i => (i : G) ∈ B ∧ -(i : G) ∈ B)

private def radius (x : G) : ℕ := min x.val (-x).val

private theorem radius_spec : ∀ x : G, x ≠ 0 →
    1 ≤ radius x ∧ radius x ≤ 50 ∧ ((radius x : G) = x ∨ (radius x : G) = -x) := by
  decide +kernel

private theorem equal_radii : ∀ x y : G, radius x = radius y → x = y ∨ x = -y := by
  decide +kernel

/-- A set of at least 32 yields an anchored, normalized 32-set for the search. -/
theorem normalized_six_pairs {A : Finset G} (free : Free A) (large : 32 ≤ A.card) :
    ∃ B : Finset G, B.card = 32 ∧ Free B ∧ 1 ∈ radii B ∧ 6 ≤ (radii B).card := by
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq large
  obtain ⟨c,six⟩ := Erdos142Centres.six_opposite_pairs T size
  let pairs := T.offDiag.filter (fun p => p.1+p.2=c+c ∧ p.1.val<p.2.val)
  change 6 ≤ pairs.card at six
  have data {p : G × G} (hp : p ∈ pairs) :
      p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ p.1+p.2=c+c ∧ p.1.val<p.2.val := by
    obtain ⟨both,tot,ord⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2,ne⟩ := Finset.mem_offDiag.mp both
    exact ⟨h1,h2,ne,tot,ord⟩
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
  let B := T.map e.symm.toEmbedding
  have member (x : G) : x ∈ B ↔ c+s*x ∈ T := Finset.mem_map_equiv
  have preimage {x : G} (hx : x ∈ T) : e.symm x ∈ B := (member _).mpr ((back x).symm ▸ hx)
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
  refine ⟨B,(Finset.card_map _).trans size,?_,?_,
    six.trans (Finset.card_le_card_of_injOn _ (fun _ hp => onRadii hp) injection)⟩
  · intro a d nd run
    apply free (c+s*a) (s*d) (mul_ne_zero hs nd)
    obtain ⟨h0,h1,h2,h3⟩ := run
    refine ⟨sub ((member _).mp h0),?_,?_,?_⟩
    · convert sub ((member _).mp h1) using 1
      ring
    · convert sub ((member _).mp h2) using 1
      ring
    · convert sub ((member _).mp h3) using 1
      ring
  · have one : e.symm p₀.1 = 1 := by
      apply e.injective
      rw [e.apply_symm_apply,image,mul_one]
      dsimp [s]
      ring
    simpa only [one,show radius (1:G)=1 by decide] using onRadii h₀

/-- The hypothesis is exactly the uncapped, six-pair finite exclusion. -/
theorem upper_of_normalized_exclusion
    (exclude : ∀ B : Finset G, B.card=32 → Free B → 1 ∈ radii B → 6 ≤ (radii B).card → False)
    {A : Finset G} (free : Free A) : A.card ≤ 31 := by
  by_contra! large
  obtain ⟨B,size,good,one,six⟩ := normalized_six_pairs free (by omega)
  exact exclude B size good one six

private def marked (x : G) : Bool := (315321467836602410603729 : ℕ).testBit x.val

/-- The 31-digit example, in the same finite group used for the upper bound. -/
theorem attained_31 : ∃ A : Finset G, A.card=31 ∧ Free A := by
  let A := Finset.univ.filter (fun x : G => marked x = true)
  have checked : ∀ a d : G, d ≠ 0 → ¬(marked a = true ∧ marked (a+d) = true ∧
      marked (a+2*d) = true ∧ marked (a+3*d) = true) := by decide +kernel
  refine ⟨A,by decide +kernel,?_⟩
  intro a d nd
  simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using checked a d nd

/-- The numerical upper-bound search supplies the single explicit premise here. -/
theorem exact_if_normalized_exclusion
    (exclude : ∀ B : Finset G, B.card=32 → Free B → 1 ∈ radii B → 6 ≤ (radii B).card → False) :
    IsGreatest {n : ℕ | ∃ A : Finset G, A.card=n ∧ Free A} 31 := by
  refine ⟨attained_31,?_⟩
  rintro n ⟨A,rfl,free⟩
  exact upper_of_normalized_exclusion exclude free

#print axioms attained_31
#print axioms exact_if_normalized_exclusion
#print axioms normalized_six_pairs
#print axioms upper_of_normalized_exclusion
end Erdos142Reduction
