import Reducao101
import CertificadoQuintas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The sharp bound for the order-five multiplicative symmetry modulo 101

The nonzero residues split into twenty orbits of five elements. A checked
binary tree proves that six orbits already contain a four-term progression.
The extra point zero gives the sharp bound of 26.
-/
namespace Erdos142Fifths
open Erdos142Reduction
open scoped BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

abbrev Idx := Fin 20
def Stable (A : Finset G) : Prop := ∀ x ∈ A, 95*x ∈ A
private def base (i : Idx) : G := 2 ^ i.val
private def point (i : Idx) (j : Fin 5) : G := 95 ^ j.val * base i
private def orbit (i : Idx) : Finset G := Finset.univ.image (point i)
private def support (I : Finset Idx) : Finset G := I.biUnion orbit

private theorem points_cover : ∀ x : G, x ≠ 0 → ∃ i : Idx, ∃ j : Fin 5, x=point i j := by
  decide +kernel

private theorem rotate_back : ∀ i : Idx, ∀ j : Fin 5,
    (95:G)^(5-j.val) * point i j = base i := by decide +kernel

private theorem power_mem {A : Finset G} (stable : Stable A) {x : G} (hx : x ∈ A)
    (j : ℕ) : (95:G)^j * x ∈ A := by
  induction j with
  | zero => simpa using hx
  | succ j ih => simpa only [pow_succ',mul_assoc] using stable _ ih

private theorem support_mono {I J : Finset Idx} (sub : I ⊆ J) : support I ⊆ support J := by
  intro x hx
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i,sub hi,mem⟩

/-- The tree records either a small remaining palette, a specific progression
in the required orbits, or a split on the membership of one orbit. -/
private def check : Cover → Finset Idx → Finset Idx → Bool
  | .small, _, allowed => decide (allowed.card ≤ 5)
  | .hit a d, needed, _ =>
      let U := support needed
      let b : G := a
      let e : G := d
      decide (e ≠ 0 ∧ b ∈ U ∧ b+e ∈ U ∧ b+2*e ∈ U ∧ b+3*e ∈ U)
  | .split i yes no, needed, allowed =>
      check yes (insert i needed) allowed && check no needed (allowed.erase i)

private theorem check_sound (cert : Cover) {I L U : Finset Idx}
    (lower : L ⊆ I) (upper : I ⊆ U) (free : Free (support I))
    (h : check cert L U = true) : I.card ≤ 5 := by
  induction cert generalizing L U with
  | small =>
    exact (Finset.card_le_card upper).trans (of_decide_eq_true h)
  | hit a d =>
    obtain ⟨nd,h0,h1,h2,h3⟩ := of_decide_eq_true h
    have add := support_mono lower
    exact False.elim (free a d nd ⟨add h0,add h1,add h2,add h3⟩)
  | split i yes no yesIH noIH =>
    obtain ⟨yesOK,noOK⟩ := Bool.and_eq_true_iff.mp h
    by_cases hi : i ∈ I
    · exact yesIH (Finset.insert_subset hi lower) upper yesOK
    · exact noIH lower (Finset.subset_erase.mpr ⟨upper,hi⟩) noOK

private theorem verified_tree : check orbitCertificate ∅ Finset.univ = true := by
  decide +kernel

theorem at_most_five_orbits (I : Finset Idx) (free : Free (support I)) : I.card ≤ 5 :=
  check_sound orbitCertificate (Finset.empty_subset _) (Finset.subset_univ _) free verified_tree

/-- Every free set closed under multiplication by 95 has at most 26 points. -/
theorem upper_26 {A : Finset G} (free : Free A) (stable : Stable A) : A.card ≤ 26 := by
  let I := Finset.univ.filter (fun i : Idx => base i ∈ A)
  have contained : support I ⊆ A := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact power_mem stable (Finset.mem_filter.mp hi).2 j.val
  have sub : A ⊆ insert 0 (support I) := by
    intro x hx
    by_cases zero : x=0
    · exact zero ▸ Finset.mem_insert_self _ _
    · obtain ⟨i,j,h⟩ := points_cover x zero
      subst x
      have mem := power_mem stable hx (5-j.val)
      rw [rotate_back] at mem
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,
          Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
  have ok : Free (support I) := by
    rintro a d nd ⟨h0,h1,h2,h3⟩
    exact free a d nd ⟨contained h0,contained h1,contained h2,contained h3⟩
  have total := at_most_five_orbits I ok
  have each : ∀ i : Idx, (orbit i).card=5 := by decide +kernel
  have size : (support I).card ≤ I.card*5 := by
    have b := Finset.card_biUnion_le (s:=I) (t:=orbit)
    simpa [support,each,nsmul_eq_mul] using b
  have one := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  omega

private def marked (x : G) : Bool := (1319818243382446828976120973891 : ℕ).testBit x.val

theorem attained_26 : ∃ A : Finset G, A.card=26 ∧ Free A ∧ Stable A := by
  let A := Finset.univ.filter (fun x : G => marked x = true)
  have free : ∀ a d : G, d ≠ 0 → ¬(marked a=true ∧ marked (a+d)=true ∧
      marked (a+2*d)=true ∧ marked (a+3*d)=true) := by decide +kernel
  have stable : ∀ x : G, marked x=true → marked (95*x)=true := by decide +kernel
  refine ⟨A,by decide +kernel,?_,?_⟩
  · intro a d nd
    simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using free a d nd
  · intro x hx
    simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using
      stable x (Finset.mem_filter.mp hx).2

theorem exact_26 : IsGreatest {n : ℕ | ∃ A : Finset G, A.card=n ∧ Free A ∧ Stable A} 26 := by
  refine ⟨attained_26,?_⟩
  rintro n ⟨A,rfl,free,stable⟩
  exact upper_26 free stable

theorem order_five : (95:G)^5=1 ∧ ∀ j : Fin 5, j ≠ 0 → (95:G)^j.val ≠ 1 := by decide

/-- Every multiplier whose order does not divide four generates the element 95. -/
private theorem generated_fifth : ∀ u : G, u≠0 → u^4≠1 → ∃ j : Fin 100, u^j.val=95 := by
  decide +kernel

/-- The 26 bound holds for every affine symmetry whose multiplier has order
divisible by five, including maps with a nonzero translation part. -/
theorem affine_upper_26 {A : Finset G} {u v : G} (free : Free A) (nz : u≠0)
    (order : u^4≠1) (invariant : ∀ x ∈ A, u*x+v ∈ A) : A.card ≤ 26 := by
  have ne : u≠1 := by
    rintro rfl
    exact order (one_pow _)
  let c := v/(1-u)
  have prod : c*(1-u)=v := div_mul_cancel₀ v (sub_ne_zero.mpr ne.symm)
  have fixed : u*c+v=c := by linear_combination -prod
  let shift := Equiv.addLeft c
  let B := A.map shift.symm.toEmbedding
  have mem (x : G) : x∈B ↔ c+x∈A := Finset.mem_map_equiv
  have closed {x : G} (hx : x∈B) : u*x∈B := by
    apply (mem _).mpr
    rw [show c+u*x=u*(c+x)+v by linear_combination -fixed]
    exact invariant _ ((mem _).mp hx)
  have power {x : G} (hx : x∈B) (j : ℕ) : u^j*x ∈ B := by
    induction j with
    | zero => simpa using hx
    | succ j ih => simpa only [pow_succ',mul_assoc] using closed ih
  obtain ⟨j,root⟩ := generated_fifth u nz order
  have stable : Stable B := by
    intro x hx
    simpa only [root] using power hx j.val
  have good : Free B := by
    rintro a d nd ⟨h0,h1,h2,h3⟩
    apply free (c+a) d nd
    exact ⟨(mem _).mp h0,by simpa only [add_assoc] using (mem _).mp h1,
      by simpa only [add_assoc] using (mem _).mp h2,
      by simpa only [add_assoc] using (mem _).mp h3⟩
  simpa only [B,Finset.card_map] using upper_26 good stable

/-- On 27 or more free marks, any nonidentity affine symmetry forces a reflection. -/
theorem reflection_of_affine {A : Finset G} {u v : G} (free : Free A) (large : 27 ≤ A.card)
    (nz : u≠0) (invariant : ∀ x ∈ A, u*x+v ∈ A) (nontrivial : u≠1 ∨ v≠0) :
    ∃ b : G, ∀ x ∈ A, b-x ∈ A := by
  by_cases unit : u=1
  · subst u
    have nv := nontrivial.resolve_left (not_not_intro rfl)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have step {y : G} (hy : y∈A) : y+v ∈ A := by simpa using invariant y hy
    have h1 := step hx
    have h2 := step h1
    have h3 := step h2
    exfalso
    apply free x v nv
    exact ⟨hx,h1,by convert h2 using 1; ring,by convert h3 using 1; ring⟩
  · have fourth : u^4=1 := by
      by_contra bad
      have small := affine_upper_26 free nz bad invariant
      omega
    have roots : ∀ x : G, x^4=1 → x≠1 → x= -1 ∨ x^2= -1 := by decide +kernel
    rcases roots u fourth unit with h | h
    · subst u
      refine ⟨v,fun x hx => ?_⟩
      convert invariant x hx using 1
      ring
    · refine ⟨u*v+v,fun x hx => ?_⟩
      have twice := invariant _ (invariant x hx)
      convert twice using 1
      linear_combination -x*h

#print axioms affine_upper_26
#print axioms reflection_of_affine
#print axioms order_five
#print axioms upper_26
#print axioms attained_26
#print axioms exact_26
end Erdos142Fifths
