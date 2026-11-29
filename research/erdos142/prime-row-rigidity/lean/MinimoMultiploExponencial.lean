import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! An elementary growth bound of base strictly larger than two for the
least common multiple of the first n integers. We use a height-one
Chebyshev–Landau factorial ratio and Legendre's formula. -/
namespace Erdos142Newton
open Finset
set_option maxHeartbeats 3000000

def top (n : ℕ) := (10*n).factorial*n.factorial
def bottom (n : ℕ) := (5*n).factorial*(4*n).factorial*(2*n).factorial

theorem floor_cost (n d : ℕ) :
    (10*n)/d+n/d ≤ (5*n)/d+(4*n)/d+(2*n)/d+1 := by
  let t := 20*n/d
  have divs (a c : ℕ) (prod : a*c=20) (pos : 0<c) : t/c=a*n/d := by
    dsimp [t]
    rw [Nat.div_div_eq_div_mul,←prod,show a*c*n=(a*n)*c by ring,Nat.mul_div_mul_right _ _ pos]
  have v10 := divs 10 2 (by decide) (by decide)
  have v1 := divs 1 20 (by decide) (by decide)
  have v5 := divs 5 4 (by decide) (by decide)
  have v4 := divs 4 5 (by decide) (by decide)
  have v2 := divs 2 10 (by decide) (by decide)
  simp only [one_mul] at v1
  rw [←v10,←v1,←v5,←v4,←v2]
  have split_ : t%20+20*(t/20)=t := Nat.mod_add_div t 20
  have rem_ := Nat.mod_lt t (by decide : 0<20)
  omega

theorem top_dvd (n : ℕ) : top n ∣ bottom n*Nat.lcmUpto (10*n) := by
  have top0 : top n ≠ 0 := by dsimp [top];exact mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have bot0 : bottom n ≠ 0 := by dsimp [bottom];simp [Nat.factorial_ne_zero]
  apply (Nat.factorization_le_iff_dvd top0 (mul_ne_zero bot0 (Nat.lcmUpto_ne_zero _))).mp
  intro p
  by_cases prime : p.Prime
  · let e := p.log (10*n)
    have val (m : ℕ) (h : m ≤ 10*n) :
        m.factorial.factorization p=∑ i∈Ico 1 (e+1),m/p^i :=
      Nat.factorization_factorial prime ((Nat.log_mono_right h).trans_lt (Nat.lt_succ_self e))
    have cost := sum_le_sum (s:=Ico 1 (e+1)) (fun i _ => floor_cost n (p^i))
    simp only [sum_add_distrib,sum_const,Nat.card_Ico,add_tsub_cancel_right,smul_eq_mul,mul_one] at cost
    have mulval {a b : ℕ} (ha : a≠0) (hb : b≠0) :
        (a*b).factorization p=a.factorization p+b.factorization p := by
      simp [Nat.factorization_mul ha hb]
    rw [mulval bot0 (Nat.lcmUpto_ne_zero _)]
    simp only [top,bottom,mulval (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      mulval (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      Nat.factorization_lcmUpto _ prime,val _ (le_refl _), val n (by omega),val (5*n) (by omega),
      val (4*n) (by omega),val (2*n) (by omega)]
    exact cost
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

def topStep (n : ℕ) := (10*n+10)*(10*n+9)*(10*n+8)*(10*n+7)*(10*n+6)*(10*n+5)*
  (10*n+4)*(10*n+3)*(10*n+2)*(10*n+1)*(n+1)
def botStep (n : ℕ) := (5*n+5)*(5*n+4)*(5*n+3)*(5*n+2)*(5*n+1)*
  (4*n+4)*(4*n+3)*(4*n+2)*(4*n+1)*(2*n+2)*(2*n+1)

theorem top_succ (n : ℕ) : top (n+1)=top n*topStep n := by
  simp only [top,topStep,Nat.mul_add,Nat.mul_one,Nat.factorial_succ];ring
theorem bottom_succ (n : ℕ) : bottom (n+1)=bottom n*botStep n := by
  simp only [bottom,botStep,Nat.mul_add,Nat.mul_one,Nat.factorial_succ];ring

theorem step_growth (n : ℕ) : 2048*botStep (n+5) ≤ topStep (n+5) := by
  unfold topStep botStep
  ring_nf
  omega

theorem ratio_growth (h : ℕ) : 2048^h*bottom (h+5) ≤ top (h+5) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [show h+1+5=(h+5)+1 by omega,bottom_succ,top_succ,pow_succ]
    have le := Nat.mul_le_mul ih (step_growth h)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using le

theorem lcm_growth (h : ℕ) : 2^(11*h) ≤ Nat.lcmUpto (10*(h+5)) := by
  let n := h+5
  have bp : 0<bottom n := by unfold bottom;positivity
  have upper := Nat.le_of_dvd (Nat.mul_pos bp (Nat.lcmUpto_pos _)) (top_dvd n)
  have lower := ratio_growth h
  rw [pow_mul,show (2:ℕ)^11=2048 by decide]
  exact Nat.le_of_mul_le_mul_right (by simpa [n,Nat.mul_comm] using lower.trans upper) bp

#print axioms lcm_growth
end Erdos142Newton
