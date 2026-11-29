import GrauLogaritmicoDoTraco
import GrauDosPolinomiosDePermutacao
import ResiduosDoTraco
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The finite prime obstruction in 555tery's affine-rigidity argument.
An actual row trace forces every tested prime that is 1 modulo its degree
to divide its highest Newton coefficient. -/
namespace Erdos142Newton
open Finset Polynomial Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2200000

variable {ell : ℕ} [Fact ell.Prime]

noncomputable def term (A : ℕ → ℤ) (k : ℕ) : (ZMod ell)[X] :=
  C ((A k:ZMod ell)/(k.factorial:ZMod ell))*descPochhammer (ZMod ell) k
noncomputable def rowPolynomial (p m : ℕ) (A : ℕ → ℤ) : (ZMod ell)[X] :=
  C (p:ZMod ell)*X + ∑ k∈range (m+1),term A k

theorem factorial_nonzero {k : ℕ} (hk : k < ell) : (k.factorial:ZMod ell)≠0 := by
  intro eq
  exact hk.not_ge (Fact.out (p:=ell.Prime) |>.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp eq))

theorem eval_term (A : ℕ → ℤ) {k : ℕ} (hk : k < ell) (x : ℕ) :
    (term (ell:=ell) A k).eval (x:ZMod ell)=(x.choose k:ZMod ell)*(A k:ZMod ell) := by
  rw [term,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp [factorial_nonzero hk]

theorem row_degree {p m : ℕ} {A : ℕ → ℤ} (mm : 1 < m) (me : m < ell) (lead : (A m:ZMod ell)≠0) :
    (rowPolynomial (ell:=ell) p m A).natDegree=m := by
  have lower : (∑ k∈range m,term (ell:=ell) A k).natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le;intro k hk
    have lt := mem_range.mp hk
    exact (natDegree_C_mul_le ..).trans ((descPochhammer_natDegree (ZMod ell) k).le.trans (by omega))
  have first : (C (p:ZMod ell)*X).natDegree ≤ 1 := (natDegree_C_mul_le ..).trans natDegree_X_le
  have top_ : (term (ell:=ell) A m).natDegree=m := by
    rw [term,natDegree_C_mul (div_ne_zero lead (factorial_nonzero me)),descPochhammer_natDegree]
  rw [rowPolynomial,sum_range_succ,←add_assoc,natDegree_add_eq_right_of_natDegree_lt,top_]
  exact (natDegree_add_le ..).trans_lt (by rw [top_];omega)

theorem row_prime_dvd {p N u L m : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (mm : 1 < m) (me : m < ell) (ellL : ell ≤ L) (div : m ∣ ell-1)
    (higher : ∀ k,m < k → k < L → coeff (fun i => (col i:ℤ)) k=0) :
    (ell:ℤ) ∣ coeff (fun i => (col i:ℤ)) m := by
  let f : ℕ → ℤ := fun i => col i
  let A := coeff f
  let P := rowPolynomial (ell:=ell) p m A
  by_contra absent
  have non : (A m:ZMod ell)≠0 := fun eq => absent ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
  have degree_ : P.natDegree=m := row_degree mm me non
  have eval_ (x : ℕ) (xe : x < ell) : P.eval (x:ZMod ell)=((x*p+col x:ℕ):ZMod ell) := by
    have trunc : partialSum f (m+1) x=f x := by
      by_cases xm : x ≤ m
      · exact interpolation_below (by omega)
      · rw [←interpolation f x];unfold partialSum
        apply sum_subset_zero_on_sdiff (range_mono (by omega : m+1 ≤ x+1)) ?_ (fun _ _ => rfl)
        intro k hk;obtain ⟨lo,hi⟩ := mem_sdiff.mp hk
        have kx := mem_range_succ_iff.mp lo
        simp only [mem_range,not_lt] at hi
        rw [show coeff f k=0 from higher k (by omega) (by omega),mul_zero]
    change (∑ k∈range (m+1),(x.choose k:ℤ)*A k)=(col x:ℤ) at trunc
    have cast_ := congrArg (Int.cast (R:=ZMod ell)) trunc
    push_cast at cast_
    change (C (p:ZMod ell)*X+∑ k∈range (m+1),term A k).eval (x:ZMod ell)=_
    rw [eval_add,eval_mul,eval_C,eval_X,eval_finsetSum]
    rw [sum_congr rfl (fun k hk => eval_term A ((mem_range_succ_iff.mp hk).trans_lt me) x),cast_]
    push_cast;ring
  have inject : Function.Injective P.eval := by
    intro a b eq
    have va := ZMod.val_lt a
    have vb := ZMod.val_lt b
    have equal : P.eval (a.val:ZMod ell)=P.eval (b.val:ZMod ell) := by simpa using eq
    rw [eval_ _ va,eval_ _ vb] at equal
    have mod_ := (ZMod.natCast_eq_natCast_iff ..).mp equal
    rcases lt_trichotomy a.val b.val with lt|same|gt
    · exact False.elim (run_noncollision pp fits hit run lt (by omega) (by omega) ellL mod_)
    · exact ZMod.val_injective _ same
    · exact False.elim (run_noncollision pp fits hit run gt (by omega) (by omega) ellL mod_.symm)
  exact Erdos142Diagonal.degree_not_divisor (ZMod ell) P (degree_ ▸ mm)
    (by simpa only [degree_,ZMod.card] using div) inject.bijective_of_finite

#print axioms row_prime_dvd
end Erdos142Newton
