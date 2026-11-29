import PolinomioDeNewtonDoPrefixo

/-! Initialization in physical coordinates. The affine term for the
starting row changes only the two lowest Newton coefficients. -/
namespace Erdos142Continuation
open Finset Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2200000

def physicalCoeff (p v : ℕ) (A : ℕ → ℤ) (i : ℕ) :=
  A i+(if i=0 then ((v*p:ℕ):ℤ) else 0)+(if i=1 then (p:ℤ) else 0)

theorem physical_form {p v m : ℕ} (A : ℕ → ℤ) (pos : 1 ≤ m) (x : ℕ) :
    form (physicalCoeff p v A) m x=form A m x+((v*p:ℕ):ℤ)+(x:ℤ)*p := by
  simp only [form,physicalCoeff,mul_add,sum_add_distrib,mul_ite,mul_zero]
  simp [show m≠0 by omega]

theorem truncated_agrees {g : ℕ → ℤ} {m T : ℕ}
    (top_ : ∀ i,m < i → i < T → coeff g i=0) {x : ℕ} (xt : x < T) :
    form (coeff g) m x=g x := by
  change partialSum g (m+1) x=g x
  by_cases low : x ≤ m
  · exact interpolation_below (by omega)
  rw [←interpolation g x];unfold partialSum
  apply sum_subset_zero_on_sdiff (range_mono (by omega : m+1 ≤ x+1)) ?_ (fun _ _ => rfl)
  intro i hi
  obtain ⟨left,right⟩ := mem_sdiff.mp hi
  have ix := mem_range_succ_iff.mp left
  simp only [mem_range,not_lt] at right
  rw [top_ _ (by omega) (by omega),mul_zero]

theorem actual_prefix {p N v T : ℕ} {H : Finset ℕ} {col : ℕ → ℕ} {f : ℕ → ℤ}
    (pp : 0 < p) (fits : (v+T)*p ≤ N) (hit : hits p N H) (run : SingletonRun p v T H col)
    (agrees : ∀ i,i < T → f i=((v+i)*p+col i:ℕ))
    (cong : ∀ d i j,i ≡ j [MOD d] → (f i:ZMod d)=(f j:ZMod d)) :
    matched p v T H f ∧ ∀ d,d.Prime → d ≤ T → reflectsResidues f d := by
  constructor
  · constructor
    · intro i hi j hj eq
      have il := mem_range.mp hi
      have jl := mem_range.mp hj
      rw [agrees i il,agrees j jl] at eq
      have same := congrArg (row p) (Nat.cast_injective (R:=ℤ) eq)
      rw [run_row pp run il,run_row pp run jl] at same
      omega
    · intro i il
      refine ⟨(v+i)*p+col i,?_,agrees i il⟩
      have positive := (run.columns i il).1
      apply (window_iff pp (by omega)).mpr
      rw [run_row pp run il]
      exact ⟨run_site run il,by omega,by omega⟩
  · intro d prime dT i j eq
    let a:=i%d
    let b:=j%d
    have ad : a < d := Nat.mod_lt _ prime.pos
    have bd : b < d := Nat.mod_lt _ prime.pos
    have ar : i ≡ a [MOD d] := (Nat.mod_modEq ..).symm
    have br : j ≡ b [MOD d] := (Nat.mod_modEq ..).symm
    have same := (cong d i a ar).symm.trans (eq.trans (cong d j b br))
    rw [agrees a (by omega),agrees b (by omega)] at same
    push_cast at same
    have off : (a:ZMod d)*p+col a=(b:ZMod d)*p+col b := by
      linear_combination same
    have cast_ : ((a*p+col a:ℕ):ZMod d)=((b*p+col b:ℕ):ZMod d) := by simpa using off
    have residue := (ZMod.natCast_eq_natCast_iff ..).mp cast_
    change a=b
    rcases lt_trichotomy a b with lt|equal|gt
    · exact False.elim (run_noncollision pp fits hit run lt (by omega) (by omega) dT residue)
    · exact equal
    · exact False.elim (run_noncollision pp fits hit run gt (by omega) (by omega) dT residue.symm)

theorem initialize_prefix {p N v T m : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (v+T)*p ≤ N) (hit : hits p N H) (run : SingletonRun p v T H col)
    (one : 1 ≤ m) (mt : m < T)
    (top_ : ∀ i,m < i → i < T → coeff (fun s => (col s:ℤ)) i=0) :
    let A:=physicalCoeff p v (coeff (fun s => (col s:ℤ)))
    matched p v T H (form A m) ∧ ∀ d,d.Prime → d ≤ T → reflectsResidues (form A m) d := by
  let g (i : ℕ) : ℤ := col i
  let A:=physicalCoeff p v (coeff g)
  have tr := run_trace pp fits hit run
  have pres : PreservesThrough g m := by
    intro x d dp upto
    have end_ : x+d < T := by omega
    have down := tr.decreasing x (x+d) (by omega) end_
    have div := tr.divisible x d dp end_
    have neg : (d:ℤ)∣(col x:ℤ)-col (x+d) := by exact_mod_cast div
    simpa only [g,neg_sub] using dvd_neg.mpr neg
  apply actual_prefix pp fits hit run
  · intro i it
    rw [physical_form _ one,truncated_agrees top_ it];push_cast;ring
  · intro d i j eq
    apply form_congruent _ eq
    intro k km
    have dv:= lcm_coeff pres k km
    by_cases h0 : k=0
    · subst k;simp [physicalCoeff,show Nat.lcmUpto 0=1 by decide]
    by_cases h1 : k=1
    · subst k;simp [physicalCoeff,show Nat.lcmUpto 1=1 by decide]
    simpa [physicalCoeff,h0,h1,g] using dv

#print axioms initialize_prefix
end Erdos142Continuation
