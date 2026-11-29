import RefinoDosRecipientes

/-! Simultaneous bounds on the two grid widths, the two sampling parameters,
and the size of the first parent at sufficiently large integer lengths. -/
namespace Erdos142TwoRounds
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid Erdos142MovingWindows
open scoped Topology
set_option maxHeartbeats 2000000

def phase (n : ℕ) := scale (Nat.log 2 n)

theorem phase_atTop : Tendsto phase atTop atTop := by
  have lim := scale_atTop.comp (level_atTop (by decide : 1<2))
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [lim.eventually_ge_atTop (b:ℝ)] with n bound
  change (b:ℝ) ≤ (phase n:ℝ) at bound
  exact_mod_cast bound

theorem stage_sizes (j : ℕ) (hj : 0<j) :
    j+1 ≤ (scale j)^12 ∧ (scale j)^12 ≤ 4096*j := by
  have id : (scale j)^12=4096^(Nat.log 4096 j+1) := by
    unfold scale
    rw [←pow_mul,Nat.mul_comm (Nat.log 4096 j+1) 12,pow_mul]
    rfl
  rw [id]
  refine ⟨Nat.lt_pow_succ_log_self (by decide) j,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4096 hj.ne')

theorem rate_antitone {a b : ℕ} (h : a≤b) : rate b ≤ rate a := by
  dsimp [rate]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem rate_double (h : ℕ) : rate (2*h)*(2:ℝ)^h = rate h := by
  rw [show 2*h=h+h by omega,rate,rate,pow_add]
  field_simp

structure Ready (k n : ℕ) : Prop where
  pos : 0<n
  large : 8 ≤ phase n
  room₀ : 4*(k*outerIndex (phase n))≤Nat.log 2 n
  room₁ : 4*(k*innerIndex k (phase n))≤Nat.log 2 n
  window : 4*(k*innerIndex k (phase n))≤8*(phase n)^4
  primes₀ : 8≤k*outerIndex (phase n)
  primes₁ : 8≤k*innerIndex k (phase n)
  err₀ : (Nat.log 2 n:ℝ)*rate (outerIndex (phase n))≤1/2
  err₁ : (Nat.log 2 n:ℝ)*rate (innerIndex k (phase n))≤1/(phase n:ℝ)
  pad : rate (innerIndex k (phase n))≤1/(phase n:ℝ)
  small₀ : rate (outerIndex (phase n)) ≤ 1/(8*(k:ℝ)^2)
  small₁ : rate (innerIndex k (phase n)) ≤ 1/(8*(k:ℝ)^2)
  logBound : log ((n:ℝ)+1) ≤ (phase n:ℝ)^12
  oldSize : (n:ℝ) ≤ (2:ℝ)^(8*(phase n)^6)*(r k n:ℝ)
  expected : 1 ≤ rate (outerIndex (phase n))*n
  short₀ : phase n ≤ 8*(phase n)^6
  short₁ : phase n ≤ lossIndex k (phase n)
  decay : rate (phase n)*(phase n:ℝ)^12 ≤ 1/(phase n:ℝ)

theorem eventually_ready {k : ℕ} (hk : 3≤k) : ∀ᶠ n : ℕ in atTop, Ready k n := by
  have decay := (tendsto_pow_const_div_const_pow_of_one_lt 13 (by norm_num : (1:ℝ)<2)).comp phase_atTop
  filter_upwards [phase_atTop.eventually_ge_atTop (4194304*(k+1)^2),
    decay.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 2] with n big poly hn
  let j := Nat.log 2 n
  let q := phase n
  change 4194304*(k+1)^2≤q at big
  change (q:ℝ)^13/(2:ℝ)^q<1 at poly
  have jp : 0<j := by dsimp [j]; exact Nat.log_pos (by decide) hn
  obtain ⟨before,after⟩ := stage_sizes j jp
  change j+1≤q^12 at before
  change q^12≤4096*j at after
  have q₈ : 8≤q := by nlinarith only [big,Nat.zero_le k,Nat.zero_le (k^2)]
  have qp : 0<q := by omega
  have kp : 0<k := by omega
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  have qpos : 0<(q:ℝ) := by exact_mod_cast qp
  have pw (i : ℕ) (hi : 1 ≤ i) : q≤q^i := by
    simpa using Nat.pow_le_pow_right qp hi
  have large₀ : 262144*k≤q := by nlinarith only [big,Nat.zero_le k,Nat.zero_le (k^2)]
  have large₁ : 2097152*k^2≤q := by nlinarith only [big,Nat.zero_le k,Nat.zero_le (k^2)]
  have room₀ : 4*(k*outerIndex q)≤j := by
    have A : 4096*(4*(k*outerIndex q))≤q^12 := calc
      _ = (262144*k)*q^6 := by dsimp [outerIndex]; ring
      _ ≤ q^6*q^6 := Nat.mul_le_mul_right _ (large₀.trans (pw 6 (by decide)))
      _ = _ := by ring
    omega
  have room₁ : 4*(k*innerIndex k q)≤j := by
    have A : 4096*(4*(k*innerIndex k q))≤q^12 := calc
      _ = (2097152*k^2)*q^3 := by dsimp [innerIndex,lossIndex]; ring
      _ ≤ q^9*q^3 := Nat.mul_le_mul_right _ (large₁.trans (pw 9 (by decide)))
      _ = _ := by ring
    omega
  have win : 4*(k*innerIndex k q)≤8*q^4 := calc
    _ = 8*((64*k^2)*q^3) := by dsimp [innerIndex,lossIndex]; ring
    _ ≤ 8*(q*q^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring
  have qOuter : q ≤ 8*q^6 := by have := pw 6 (by decide); omega
  have qLoss : q ≤ lossIndex k q := calc
    _ ≤ q^3 := pw 3 (by decide)
    _ ≤ (64*k)*q^3 := by simpa only [one_mul] using Nat.mul_le_mul_right (q^3) (show 1 ≤ 64*k by omega)
  have h₀ : q≤outerIndex q := by dsimp [outerIndex]; omega
  have h₁ : q ≤ innerIndex k q := by dsimp [innerIndex]; omega
  have k₀ : outerIndex q ≤ k*outerIndex q := by simpa using Nat.mul_le_mul_right (outerIndex q) (show 1≤k by omega)
  have k₁ : innerIndex k q ≤ k*innerIndex k q := by simpa using Nat.mul_le_mul_right (innerIndex k q) (show 1≤k by omega)
  have polynomial : (q:ℝ)^13 ≤ (2:ℝ)^q := ((div_lt_one (by positivity)).mp poly).le
  have decayQ : rate q*(q:ℝ)^12 ≤ 1/(q:ℝ) := by
    dsimp [rate]; field_simp
    nlinarith only [polynomial]
  have tiny (h : ℕ) (inc : q≤h) : (j:ℝ)*rate h ≤ 1/(q:ℝ) := calc
    _ ≤ (q:ℝ)^12*rate q := mul_le_mul (by exact_mod_cast (show j≤q^12 by omega))
      (rate_antitone inc) (by dsimp [rate]; positivity) (by positivity)
    _ ≤ _ := by rw [mul_comm]; exact decayQ
  have qPow : (q:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le
  have baseRate : rate q ≤ 1/(q:ℝ) := div_le_div_of_nonneg_left (by norm_num) qpos qPow
  have kk : 8*(k:ℝ)^2 ≤ q := by exact_mod_cast (show 8*k^2≤q by omega)
  have stop := baseRate.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<8*(k:ℝ)^2) kk)
  have half : 1/(q:ℝ) ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by exact_mod_cast (show 2≤q by omega))
  have length : (n:ℝ)+1 ≤ (2:ℝ)^(j+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have lb : log ((n:ℝ)+1) ≤ (q:ℝ)^12 := by
    have le := log_le_log (by positivity : 0<(n:ℝ)+1) length
    rw [log_pow] at le
    have c : (((j+1:ℕ):ℝ))≤(q:ℝ)^12 := by exact_mod_cast before
    have mult := mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg (α:=ℝ) (j+1))
    linarith
  have ln : log (n:ℝ) ≤ ((q^6:ℕ):ℝ)^2 := by
    have le := (log_le_log (by positivity : 0<(n:ℝ)) (by linarith : (n:ℝ) ≤ (n:ℝ)+1)).trans lb
    rw [Nat.cast_pow,←pow_mul]
    exact le
  have old := behrend_power hk (by omega : 0<n) ln
  have count : 1 ≤ rate (outerIndex q)*(n:ℝ) := by
    have ex : outerIndex q≤j := by omega
    have ns := (Nat.pow_le_pow_right (by decide : 0<2) ex).trans (Nat.pow_log_le_self 2 (by omega : n≠0))
    have re : (2:ℝ)^(outerIndex q) ≤ n := by exact_mod_cast ns
    dsimp [rate]; field_simp; exact re
  exact ⟨by omega,q₈,room₀,room₁,win,q₈.trans (h₀.trans k₀),q₈.trans (h₁.trans k₁),
    (tiny _ h₀).trans half,tiny _ h₁,(rate_antitone h₁).trans baseRate,(rate_antitone h₀).trans stop,
    (rate_antitone h₁).trans stop,lb,old,count,qOuter,qLoss,decayQ⟩

#print axioms eventually_ready
end Erdos142TwoRounds
