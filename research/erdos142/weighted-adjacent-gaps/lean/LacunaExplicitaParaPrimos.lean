import NenhumPrimoAtingeUm

namespace Erdos142PrimeDigits
open Real Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness Erdos142ScaleLoss
set_option maxHeartbeats 2000000

theorem exceeds_cube {p j : ℕ} (hp : 3≤p) (long : 16*(p:ℝ)^2*log p < j) :
    (p-1)^j < r p (p^j) := by
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast (show 1<p by omega))
  have jp : (0:ℝ)<j := lt_trans (by positivity) long
  let v := sqrt ((j:ℝ)*log p)
  have vv : v^2=(j:ℝ)*log p := sq_sqrt (mul_nonneg jp.le lp.le)
  have squares : (4*(p:ℝ)*v)^2 < (j:ℝ)^2 := by
    calc
      (4*(p:ℝ)*v)^2 = 16*(p:ℝ)^2*((j:ℝ)*log p) := by rw [mul_pow,vv]; ring
      _ < (j:ℝ)^2 := by nlinarith only [mul_lt_mul_of_pos_left long jp]
  have gap : 4*v < (j:ℝ)/p := (lt_div_iff₀ pp).mpr (by
    have h : 4*(p:ℝ)*v < j := by nlinarith only [squares,jp,sq_nonneg (4*(p:ℝ)*v-j)]
    linarith only [h])
  have single : ((p-1:ℕ):ℝ)/p ≤ exp (-(1/(p:ℝ))) := by
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
    calc
      ((p:ℝ)-1)/p = -(1/(p:ℝ))+1 := by field_simp; ring
      _ ≤ _ := add_one_le_exp _
  have high : (((p-1:ℕ):ℝ)/p)^j < exp (-4*v) := by
    calc
      _ ≤ exp (-(1/(p:ℝ)))^j := pow_le_pow_left₀ (by positivity) single j
      _ = exp (-((j:ℝ)/p)) := by rw [←exp_nat_mul]; congr 1; ring
      _ < exp (-4*v) := exp_lt_exp.mpr (by linarith only [gap])
  have low := behrend_density hp (p^j) (pow_pos (by omega) _)
  change exp (-4*sqrt (log ((p^j:ℕ):ℝ)))≤(r p (p^j):ℝ)/((p^j:ℕ):ℝ) at low
  push_cast at low
  rw [log_pow] at low
  rw [div_pow] at high
  have strict := (div_lt_div_iff_of_pos_right (pow_pos pp j)).mp (high.trans_le low)
  exact_mod_cast strict

theorem gap_at_power {p j : ℕ} (prime : p.Prime) (hp : 3≤p) (excess : (p-1)^j < r p (p^j)) :
    1+1/(p:ℝ)^j ≤ bestFactor p := by
  let c := bestFactor p
  obtain ⟨A,_,free,bound⟩ := (best_is_attained hp).1
  obtain ⟨n,hn,miss⟩ := prefix_shortfall prime excess free
  have gap : (count A n:ℝ)+1≤r p n := by exact_mod_cast (show count A n+1≤r p n by omega)
  have room : (count A n:ℝ)≤(p:ℝ)^j := by
    exact_mod_cast (free_count_le free n).trans ((interval_cap p n).trans hn)
  have nz : 0≤c-1 := sub_nonneg.mpr (best_range hp).1
  have needed : (1:ℝ)≤(c-1)*count A n := by
    have boundn := bound n
    change (r p n:ℝ)≤c*count A n at boundn
    nlinarith only [gap,boundn]
  have mult := needed.trans (mul_le_mul_of_nonneg_left room nz)
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have ratio := (div_le_iff₀ (pow_pos pp j)).mpr mult
  change 1+1/(p:ℝ)^j ≤ c
  linarith only [ratio]

theorem explicit_prime_gap {p : ℕ} (prime : p.Prime) (hp : 3≤p) :
    1+1/(p:ℝ)^(17*p^3) ≤ bestFactor p := by
  apply gap_at_power prime hp
  apply exceeds_cube hp
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have logarithm : log (p:ℝ) ≤ p := (log_le_sub_one_of_pos pp).trans (by linarith)
  push_cast
  calc
    16*(p:ℝ)^2*log p ≤ 16*(p:ℝ)^2*p := mul_le_mul_of_nonneg_left logarithm (by positivity)
    _ < 17*(p:ℝ)^3 := by nlinarith only [pow_pos pp 3]

#print axioms explicit_prime_gap
end Erdos142PrimeDigits
