import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Newton interpolation for a congruence-preserving finite integer trace.
The lcm divisibility is classical (Cégielski, Grigorieff and Guessarian).
555tery applies it to singleton traces in the prime-row problem. -/
namespace Erdos142Newton
open Finset
open scoped fwdDiff
set_option maxHeartbeats 2000000

def coeff (f : ℕ → ℤ) (k : ℕ) := (fwdDiff 1)^[k] f 0
def partialSum (f : ℕ → ℤ) (k x : ℕ) := ∑ i∈range k,(x.choose i:ℤ)*coeff f i

theorem interpolation (f : ℕ → ℤ) (x : ℕ) : partialSum f (x+1) x=f x := by
  simpa [partialSum,coeff,nsmul_eq_mul] using (shift_eq_sum_fwdDiff_iter (1:ℕ) f x 0).symm

theorem interpolation_below {f : ℕ → ℤ} {x k : ℕ} (h : x<k) : partialSum f k x=f x := by
  rw [←interpolation f x]
  unfold partialSum
  symm
  apply sum_subset_zero_on_sdiff (range_mono h) ?_ (fun _ _ => rfl)
  intro i hi
  have n := (mem_sdiff.mp hi).2
  have low : x < i := by simp only [mem_range] at n;omega
  simp [Nat.choose_eq_zero_of_lt low]

theorem binom_period (x d k : ℕ) (pos : 0<d) :
    (d:ℤ) ∣ (Nat.lcmUpto k:ℤ)*(((x+d).choose k:ℤ)-x.choose k) := by
  have identity : (x+d).choose k=x.choose k+
      ∑ i∈range k,d.choose (i+1)*x.choose (k-(i+1)) := by
    rw [Nat.add_comm x d,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
    simp [add_comm]
  rw [identity,Nat.cast_add,add_sub_cancel_left]
  push_cast
  rw [mul_sum]
  apply Finset.dvd_sum
  intro i hi
  have lim : i+1 ≤ k := mem_range.mp hi
  have small : i+1 ∣ Nat.lcmUpto k := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨by omega,lim⟩)
  obtain ⟨u,hu⟩ := small
  have dg := Nat.add_one_mul_choose_eq (d-1) i
  rw [show d-1+1=d by omega] at dg
  have term : d ∣ Nat.lcmUpto k*(d.choose (i+1)*x.choose (k-(i+1))) := by
    refine ⟨(d-1).choose i*u*x.choose (k-(i+1)),?_⟩
    rw [hu]
    calc
      _ = (d.choose (i+1)*(i+1))*(u*x.choose (k-(i+1))) := by ring
      _ = _ := by rw [←dg];ring
  exact_mod_cast term

def PreservesThrough (f : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ x d,0<d → x+d≤n → (d:ℤ) ∣ f (x+d)-f x

theorem lcm_coeff {f : ℕ → ℤ} {n : ℕ} (pres : PreservesThrough f n) (k : ℕ) (kn : k≤n) :
    (Nat.lcmUpto k:ℤ) ∣ coeff f k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply Int.ofNat_dvd_left.mpr
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨dp,dk⟩ := mem_Icc.mp hd
    change d ∣ (coeff f k).natAbs
    apply Int.ofNat_dvd_left.mp
    let x := k-d
    have xk : x<k := by dsimp [x];omega
    have xd : x+d=k := by dsimp [x];omega
    have pc := pres x d dp (xd ▸ kn)
    rw [xd] at pc
    have part : (d:ℤ) ∣ partialSum f k k-partialSum f k x := by
      unfold partialSum;rw [←sum_sub_distrib]
      apply Finset.dvd_sum
      intro i hi
      have ik := mem_range.mp hi
      obtain ⟨a,eq⟩ := ih i ik (ik.le.trans kn)
      have step := dvd_mul_of_dvd_left (binom_period x d i dp) a
      rw [xd] at step
      convert step using 1 <;> rw [eq] <;> ring
    rw [interpolation_below xk] at part
    have at_k := interpolation f k
    change (∑ i∈range (k+1),(k.choose i:ℤ)*coeff f i)=f k at at_k
    rw [sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at at_k
    change partialSum f k k+coeff f k=f k at at_k
    have total := dvd_sub pc part
    have eq : (f k-f x)-(partialSum f k k-f x)=coeff f k := by omega
    rwa [eq] at total

#print axioms lcm_coeff
end Erdos142Newton
