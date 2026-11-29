import DensidadeDaPerda

/-! A uniform, explicit upper bound for the number of near-exact lengths below N. -/
namespace Erdos142QuantitativeLoss
open Finset Erdos142DensityLoss Erdos142FactorialSieve Real
set_option maxHeartbeats 2400000

private theorem log_cost (Q : ℕ) : log ((Q:ℝ)+1) ≤ harmonicSum Q := by
  simpa [harmonicSum,harmonic_eq_sum_Icc,one_div] using log_add_one_le_harmonic Q

theorem finite_error {Q : ℕ} (hQ : 3≤Q) (N : ℕ) :
    ((subcritical Q N).card:ℝ)*log ((Q:ℝ)+1) ≤
      ((Q:ℝ)+3)*Q.factorial*log ((Q:ℝ)+1)+4*N := by
  let F := Q.factorial
  let L := log ((Q:ℝ)+1)
  have lp : 0≤L := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) Q] : (1:ℝ)≤Q+1)
  have Fp : 0<(F:ℝ) := by exact_mod_cast Q.factorial_pos
  have tot : (F.totient:ℝ)≤F := by exact_mod_cast Nat.totient_le F
  have sieve := (mul_le_mul_of_nonneg_left (log_cost Q) (Nat.cast_nonneg F.totient)).trans (harmonic_sieve Q)
  change (F.totient:ℝ)*L≤2*F at sieve
  have cost : ((subcritical Q N).card:ℝ) ≤ ((Q:ℝ)+1)*F+2*((F.totient:ℝ)*((N/F:ℕ)+1)) := by
    exact_mod_cast count_subcritical Q N hQ
  have a := mul_le_mul_of_nonneg_right cost lp
  have b := mul_le_mul_of_nonneg_right sieve (Nat.cast_nonneg (N/F))
  have c := mul_le_mul_of_nonneg_right tot lp
  have floorBound : ((N/F:ℕ):ℝ)*(F:ℝ)≤N := by exact_mod_cast Nat.div_mul_le_self N F
  change ((subcritical Q N).card:ℝ)*L ≤ ((Q:ℝ)+3)*F*L+4*N
  nlinarith only [a,b,c,floorBound]

private theorem factorial_cost {Q : ℕ} (hQ : 3≤Q) :
    ((Q:ℝ)+3)*Q.factorial*log ((Q:ℝ)+1) ≤ exp ((Q:ℝ)^2) := by
  have q3 : (3:ℝ)≤Q := by exact_mod_cast hQ
  have qp : (0:ℝ)<Q := by linarith
  have lsmall : log (Q:ℝ) ≤ (Q:ℝ)/2 := by
    have a := log_le_sub_one_of_pos (div_pos qp (by norm_num : (0:ℝ)<2))
    rw [log_div qp.ne' (by norm_num : (2:ℝ)≠0)] at a
    have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [a,b]
  have log_bound : log ((Q:ℝ)+1)≤Q := by
    simpa using log_le_sub_one_of_pos (show 0<(Q:ℝ)+1 by positivity)
  have factors : ((Q:ℝ)+3)*log ((Q:ℝ)+1)≤(Q:ℝ)^3 := by
    have a := mul_le_mul_of_nonneg_left log_bound (show (0:ℝ)≤Q+3 by positivity)
    have b : (Q:ℝ)+3 ≤ (Q:ℝ)^2 := by nlinarith [sq_nonneg ((Q:ℝ)-2)]
    have c := mul_le_mul_of_nonneg_right b qp.le
    nlinarith only [a,c]
  have fac : (Q.factorial:ℝ)≤(Q:ℝ)^Q := by exact_mod_cast Nat.factorial_le_pow Q
  have bound : ((Q:ℝ)+3)*Q.factorial*log ((Q:ℝ)+1)≤(Q:ℝ)^(Q+3) := by
    have both := mul_le_mul factors fac (Nat.cast_nonneg Q.factorial) (pow_nonneg qp.le 3)
    rw [pow_add]
    nlinarith only [both]
  apply bound.trans
  apply (log_le_iff_le_exp (pow_pos qp _)).mp
  rw [log_pow,Nat.cast_add,Nat.cast_ofNat]
  have a := mul_le_mul_of_nonneg_left lsmall (show (0:ℝ)≤Q+3 by positivity)
  have b := mul_le_mul_of_nonneg_right (show (Q:ℝ)+3≤2*Q by linarith) (show (0:ℝ)≤Q/2 by positivity)
  nlinarith only [a,b]

noncomputable def cutoff (N : ℕ) := ⌊sqrt (log N)⌋₊

theorem double_log_bound {N : ℕ} (large : 9 ≤ log (N:ℝ)) :
    ((subcritical (cutoff N) N).card:ℝ)*log (log N) ≤ 10*N := by
  let Q := cutoff N
  have np : (0:ℝ)<N := by
    by_contra! neg
    have z : N=0 := by exact_mod_cast le_antisymm neg (Nat.cast_nonneg N)
    norm_num [z] at large
  have lg : 0≤log (N:ℝ) := by linarith only [large]
  have sroot := sq_sqrt lg
  have sn := sqrt_nonneg (log (N:ℝ))
  have hQ : 3≤Q := Nat.le_floor (by push_cast; nlinarith only [sroot,sn,large])
  have floorBound : (Q:ℝ) ≤ sqrt (log (N:ℝ)) := Nat.floor_le sn
  have power : (Q:ℝ)^2≤log (N:ℝ) := by
    have le := pow_le_pow_left₀ (Nat.cast_nonneg Q) floorBound 2
    rwa [sroot] at le
  have cap := (factorial_cost hQ).trans (show exp ((Q:ℝ)^2)≤N by simpa [exp_log np] using exp_le_exp.mpr power)
  have small := finite_error hQ N
  have larger : sqrt (log (N:ℝ)) < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have sl : 0<sqrt (log (N:ℝ)) := sqrt_pos.mpr (by linarith)
  have logOrder := log_lt_log sl larger
  rw [log_sqrt lg] at logOrder
  have d := mul_le_mul_of_nonneg_left logOrder.le (Nat.cast_nonneg (subcritical Q N).card)
  change ((subcritical Q N).card:ℝ)*log (log N) ≤ 10*N
  nlinarith only [small,cap,d]

theorem exact_count_bound {N : ℕ} (large : 9 ≤ log (N:ℝ)) :
    ((exactLengths N).card:ℝ) ≤ 10*N/log (log N) := by
  have lg : 0 < log (log (N:ℝ)) := log_pos (by linarith)
  have hq : 0 < cutoff N := by
    change 0<⌊sqrt (log (N:ℝ))⌋₊
    apply Nat.le_floor
    push_cast
    nlinarith [sq_sqrt (show 0≤log (N:ℝ) by linarith),sqrt_nonneg (log (N:ℝ))]
  have sub : exactLengths N⊆subcritical (cutoff N) N := by
    intro k mem
    obtain ⟨kr,hk,eq⟩ := mem_filter.mp mem
    apply mem_filter.mpr
    refine ⟨kr,?_⟩
    rw [eq]
    have p : (0:ℝ)<1/((cutoff N:ℝ)*k) := by positivity
    linarith
  have cmp : ((exactLengths N).card:ℝ) ≤ (subcritical (cutoff N) N).card := by exact_mod_cast card_le_card sub
  exact (le_div_iff₀ lg).mpr ((mul_le_mul_of_nonneg_right cmp lg.le).trans (double_log_bound large))

#print axioms double_log_bound
#print axioms exact_count_bound
end Erdos142QuantitativeLoss
