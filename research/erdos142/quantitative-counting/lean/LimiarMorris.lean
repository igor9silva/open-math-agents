import RegularidadeMovel

/-! The integer scale used in Morris--Ortega--Rué, Proposition 4.1 and
Lemma 4.2. The rounding to an integer is included. The only unproved input
in `rankin_threshold` is its explicitly stated cubic-root lower bound. -/
namespace Erdos142MorrisThreshold
open Finset Real Filter Erdos142ScaleLoss Erdos142MovingWindows Erdos142DyadicMass Erdos142LogDensity
open scoped Topology BigOperators
set_option maxHeartbeats 2400000

noncomputable def inner (n : ℕ) : ℕ := ⌊(n:ℝ)*exp (-sqrt (log (n:ℝ)))⌋₊

def fails (k n : ℕ) : Prop := density k n < (1-1/log (log (n:ℝ)))*density k (inner n)

private theorem log_two_lo : (1:ℝ)/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h ⊢
  linarith

private theorem covers (j : ℕ) : j+1 ≤ (scale j)^12 := by
  have eq : (scale j)^12=4096^(Nat.log 4096 j+1) := by
    dsimp [scale]
    rw [←pow_mul,Nat.mul_comm (Nat.log 4096 j+1) 12,pow_mul]
    rfl
  rw [eq]
  exact Nat.lt_pow_succ_log_self (by decide) j

private theorem log_between {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ log (n:ℝ) ∧ (Nat.log 2 n:ℝ)*log 2 ≤ log (n:ℝ) ∧
      log (n:ℝ) ≤ ((scale (Nat.log 2 n):ℝ)^6)^2 := by
  let j := Nat.log 2 n
  have lo : (2:ℝ)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n≠0 by omega)
  have hi : (n:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have first := log_le_log (by norm_num : 0 < (2:ℝ)^2) (by exact_mod_cast hn : (2:ℝ)^2 ≤ n)
  have below := log_le_log (by positivity : 0 < (2:ℝ)^j) lo
  have above := log_le_log (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ)) hi
  rw [log_pow] at first below above
  have cover : ((j+1:ℕ):ℝ) ≤ (scale j:ℝ)^12 := by exact_mod_cast covers j
  have l₁ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨by norm_num at first; linarith only [first,log_two_lo],below,?_⟩
  change log (n:ℝ) ≤ ((scale j:ℝ)^6)^2
  nlinarith only [above,cover,mul_le_mul_of_nonneg_left l₁ (by positivity : 0 ≤ ((j+1:ℕ):ℝ))]

theorem inner_window {n : ℕ} (large : 4 ≤ n) :
    2^(Nat.log 2 n-8*(scale (Nat.log 2 n))^6) ≤ inner n ∧ inner n ≤ n := by
  let j := Nat.log 2 n
  let q := scale j
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨one,below,above⟩ := log_between large
  have root := sqrt_le_sqrt above
  rw [sqrt_sq (by positivity)] at root
  have lnpositive := sqrt_nonneg (log (n:ℝ))
  have sq := sq_sqrt (by linarith only [one] : 0 ≤ log (n:ℝ))
  have smallroot : sqrt (log (n:ℝ)) ≤ log (n:ℝ) := by
    have ord := sqrt_le_sqrt one
    rw [sqrt_one] at ord
    nlinarith only [sq,mul_nonneg lnpositive (sub_nonneg.mpr ord)]
  have logs : ((j-8*q^6:ℕ):ℝ)*log 2 ≤ log (n:ℝ)-sqrt (log (n:ℝ)) := by
    by_cases fits : 8*q^6 ≤ j
    · rw [Nat.cast_sub fits,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      change sqrt (log (n:ℝ)) ≤ (q:ℝ)^6 at root
      change (j:ℝ)*log 2 ≤ log (n:ℝ) at below
      nlinarith only [below,root,mul_le_mul_of_nonneg_right log_two_lo (by positivity : 0 ≤ (q:ℝ)^6),show 0 ≤ (q:ℝ)^6 by positivity]
    · rw [Nat.sub_eq_zero_of_le (by omega : j ≤ 8*q^6)]
      simpa using sub_nonneg.mpr smallroot
  have exp_order := exp_le_exp.mpr logs
  rw [←log_pow,exp_log (by positivity),exp_sub,exp_log n₀] at exp_order
  constructor
  · apply Nat.le_floor
    simpa only [Nat.cast_pow,Nat.cast_ofNat,exp_neg,div_eq_mul_inv,j,q] using exp_order
  · apply Nat.floor_le_of_le
    apply (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith only [lnpositive])) n₀.le).trans_eq
    ring

private theorem threshold {n : ℕ} (large : 8 ≤ n) (late : 528 ≤ scale (Nat.log 2 n)) :
    0 < log (log (n:ℝ)) ∧ log (log (n:ℝ)) ≤ (scale (Nat.log 2 n):ℝ) := by
  let q := scale (Nat.log 2 n)
  obtain ⟨one,_,top⟩ := log_between (by omega : 4 ≤ n)
  have first := log_le_log (by norm_num : 0 < (2:ℝ)^3) (by exact_mod_cast large : (2:ℝ)^3 ≤ n)
  rw [log_pow] at first
  have loglog := log_le_log (by linarith only [one] : 0 < log (n:ℝ)) top
  rw [log_pow,log_pow] at loglog
  have qq : (528:ℝ) ≤ q := by exact_mod_cast late
  have pos : 0 < (q:ℝ) := by linarith only [qq]
  have tangent := log_le_sub_one_of_pos (div_pos pos (by norm_num : 0 < (24:ℝ)))
  rw [log_div pos.ne' (by norm_num)] at tangent
  have const := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)
  change _ ≤ (2:ℝ)*(6*log (q:ℝ)) at loglog
  norm_num at first
  exact ⟨log_pos (by linarith only [first,log_two_lo]),by linarith only [const,tangent,qq,loglog]⟩

theorem eventual_detection (k : ℕ) : ∀ᶠ n : ℕ in atTop, fails k n → bad k 6 n := by
  have qlim := scale_atTop.comp (level_atTop (by decide : 1 < 2))
  have largeq : ∀ᶠ n : ℕ in atTop, (528:ℝ) ≤ (scale (Nat.log 2 n):ℝ) := qlim.eventually_ge_atTop 528
  filter_upwards [eventually_ge_atTop 8,largeq] with n large late fail
  obtain ⟨pos,cmp⟩ := threshold large (by exact_mod_cast late)
  obtain ⟨lo,hi⟩ := inner_window (by omega : 4 ≤ n)
  have mult := sub_le_sub_left (one_div_le_one_div_of_le pos cmp) (1:ℝ)
  have dn : 0 ≤ density k (inner n) := by unfold density; positivity
  exact ⟨inner n,lo,hi,fail.le.trans (mul_le_mul_of_nonneg_right mult dn)⟩

/-- Finitely many omitted starting values do not affect logarithmic density. -/
theorem transfer {P Q : ℕ → Prop} (later : ∀ᶠ n in atTop, P n → Q n)
    (null : Tendsto (fun N : ℕ => mass Q N/log (N:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => mass P N/log (N:ℝ)) atTop (𝓝 0) := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp later
  let f (n : ℕ) : ℝ := if P n then 1/(n:ℝ) else 0
  let g (n : ℕ) : ℝ := if Q n then 1/(n:ℝ) else 0
  have cap (N : ℕ) (big : max 1 M ≤ N) : mass P N ≤ (max 1 M:ℕ)+mass Q N := by
    change (∑ n ∈ Ico 1 N, f n) ≤ _
    rw [←sum_Ico_consecutive f (le_max_left 1 M) big]
    have early : (∑ n ∈ Ico 1 (max 1 M),f n) ≤ (max 1 M:ℕ) := by
      calc
        _ ≤ ∑ _n ∈ Ico 1 (max 1 M), (1:ℝ) := by
          apply sum_le_sum
          intro n hn
          have low : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
          dsimp only [f]; split_ifs
          · exact (div_le_one (by linarith)).mpr low
          · norm_num
        _ ≤ _ := by simp
    have remain : (∑ n ∈ Ico (max 1 M) N, f n) ≤ mass Q N := by
      calc
        _ ≤ ∑ n ∈ Ico (max 1 M) N, g n := by
          apply sum_le_sum
          intro n hn
          have use := hM n ((le_max_right 1 M).trans (mem_Ico.mp hn).1)
          dsimp [f,g]; split_ifs <;> first | contradiction | positivity | simp_all
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (le_max_left 1 M))
          (fun n _ _ => by dsimp [g]; split_ifs <;> positivity)
    exact add_le_add early remain
  have loglim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun N : ℕ => ((max 1 M:ℕ):ℝ)/log (N:ℝ)+mass Q N/log N) atTop (𝓝 0) := by
    simpa only [zero_add,Function.comp_apply] using (tendsto_const_nhds.div_atTop loglim).add null
  apply squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_ge_atTop 2] with N large
    exact div_nonneg (mass_nonneg _ _) (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  · filter_upwards [eventually_ge_atTop (max 2 M)] with N large
    rw [←add_div]
    exact div_le_div_of_nonneg_right (cap N (by omega)) (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

theorem rankin_threshold {k : ℕ} (hk : 3 ≤ k) (rankin : RankinBound k) :
    Tendsto (fun N : ℕ => mass (fails k) N/log (N:ℝ)) atTop (𝓝 0) :=
  transfer (eventual_detection _) (rankin_moving hk rankin)

#print axioms eventual_detection
#print axioms rankin_threshold
end Erdos142MorrisThreshold
