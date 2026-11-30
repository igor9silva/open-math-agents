import Mathlib

/-! A small-prime reservoir for adaptive divisibility covers. Taking a
fourth power of lcm(1,...,y) gives both the required size bound and a
simple finite count of all steps not stripped of small prime factors. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2400000

def reservoir (y : ℕ) := (Nat.lcmUpto y)^4
def excessPower (q y : ℕ) := q^(4*q.log y+1)
def exceptional (N y : ℕ) := (Nat.primesLE y).biUnion
  (fun q => (range (N+1)).filter (fun d => d≠0 ∧ excessPower q y∣d))

theorem reservoir_height (y : ℕ) :
    Real.log (reservoir y) ≤ 4*(Real.log 4+4)*y := by
  have bound:=Chebyshev.psi_le_const_mul_self (x:=(y:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at bound
  simp only [reservoir,Nat.cast_pow,Real.log_pow]
  norm_num
  linarith

theorem power_large {q y : ℕ} (prime : q.Prime) (qy : q ≤ y) : y^2 < excessPower q y := by
  have e:=Nat.log_pos prime.one_lt qy
  have rise:=Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self prime.one_lt y) (by decide : 2≠0)
  have cmp:=Nat.pow_le_pow_right prime.pos (by omega : (q.log y+1)*2 ≤ 4*q.log y+1)
  rw [←pow_mul] at rise
  exact rise.trans_le cmp

theorem exceptional_count (N : ℕ) {y : ℕ} (yp : 0 < y) :
    y*(exceptional N y).card ≤ N := by
  have upper (q : ℕ) (hq : q∈Nat.primesLE y) :
      ((range (N+1)).filter (fun d => d≠0 ∧ excessPower q y∣d)).card ≤ N/y^2 := by
    obtain ⟨qy,prime⟩ := Nat.mem_primesLE.mp hq
    rw [Nat.card_multiples']
    exact Nat.div_le_div_left (power_large prime qy).le (pow_pos yp _)
  have le := (card_biUnion_le (s:=Nat.primesLE y) (t:=fun q => (range (N+1)).filter (fun d => d≠0 ∧ excessPower q y∣d))).trans (sum_le_sum upper)
  simp only [sum_const,nsmul_eq_mul] at le
  have subs : Nat.primesLE y⊆Icc 1 y := by
    intro q h;obtain ⟨qy,p⟩:=Nat.mem_primesLE.mp h
    exact mem_Icc.mpr ⟨p.pos,qy⟩
  have sz : (Nat.primesLE y).card ≤ y := (card_le_card subs).trans (by simp [Nat.card_Icc])
  have num:=Nat.mul_le_mul_left y (le.trans (Nat.mul_le_mul_right _ sz))
  change y*(exceptional N y).card ≤ y*(y*(N/y^2)) at num
  rw [←Nat.mul_assoc,←pow_two] at num
  exact num.trans (Nat.mul_div_le ..)

theorem remainder_is_rough {y N d q : ℕ} (dp : 0 < d) (dn : d ≤ N)
    (good : d∉exceptional N y) (prime : q.Prime)
    (divides : q∣d/(d.gcd (reservoir y))) : y < q := by
  by_contra! qy
  let Q:=reservoir y
  let g:=d.gcd Q
  have gp : 0 < g := Nat.gcd_pos_of_pos_left Q dp
  have reduced := Nat.coprime_div_gcd_div_gcd gp
  have cop : Nat.Coprime q (Q/g) := prime.coprime_iff_not_dvd.mpr (by
    intro bad;apply prime.not_dvd_one
    exact reduced.gcd_eq_one ▸ Nat.dvd_gcd divides bad)
  have lim:=Nat.pow_log_le_self q (by have:=prime.pos;omega : y≠0)
  have one : 1 ≤ q^q.log y := pow_pos prime.pos _
  have base : q^q.log y ∣ Nat.lcmUpto y := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨one,lim⟩)
  have raised := pow_dvd_pow_of_dvd base 4
  have product : q^(4*q.log y)∣g*(Q/g) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),Nat.mul_comm 4, pow_mul]
    exact raised
  have in_g := (cop.pow_left (4*q.log y)).dvd_of_dvd_mul_right product
  have all_ : excessPower q y∣d := by
    have both := Nat.mul_dvd_mul in_g divides
    rwa [←pow_succ,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at both
  exact good (mem_biUnion.mpr ⟨q,Nat.mem_primesLE.mpr ⟨qy,prime⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega),dp.ne',all_⟩⟩)

#print axioms reservoir_height
#print axioms exceptional_count
#print axioms remainder_is_rough
end Erdos142Adaptive
