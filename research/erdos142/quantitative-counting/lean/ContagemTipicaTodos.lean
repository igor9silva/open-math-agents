import ParametrosDeDuasRodadas
import ContagemEmDoisEstagios

/-! An independent two-round proof of the qualitative density-one counting
theorem for every fixed k ≥ 3, including k=3 and k=4. The earlier theorem
of Pollard and OpenAI Codex has a stronger quantitative mean estimate:
https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d .
Here both rounds use padded ordinary prime-step grids and the upper estimate
for the first parent uses a single digit product and Behrend's bound. -/
namespace Erdos142TwoRounds
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid Erdos142CountingTransfer
  Erdos142MovingWindows Erdos142Counting Erdos142DyadicMass Erdos142LogDensity
open scoped Topology
set_option maxHeartbeats 2900000

noncomputable def entropyConstant (k : ℕ) : ℝ := 136*(k:ℝ)^2+2

/-- The combined fingerprint bill, reusable for weighted enumeration. -/
theorem entropy_payment {k n : ℕ} (data : Ready k n) :
    let q := phase n
    let A := 16*(2:ℝ)^(lossIndex k q)*(r k n:ℝ)
    (8*(k:ℝ)^2*rate (outerIndex q)*n+8*(k:ℝ)^2*rate (innerIndex k q)*A+2)*
      log ((n:ℝ)+1) ≤ entropyConstant k*(1/(q:ℝ))*(r k n:ℝ) := by
  let q := phase n
  let R : ℝ := r k n
  let t := 8*q^6
  let a := lossIndex k q
  let A := 16*(2:ℝ)^a*R
  have rr : 0 ≤ R := Nat.cast_nonneg _
  have ln : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have eq₀ : outerIndex q=2*t := by dsimp [outerIndex,t]; ring
  have h₀ : rate (outerIndex q)*(n:ℝ) ≤ rate q*R := calc
    _ ≤ rate (outerIndex q)*((2:ℝ)^t*R) :=
      mul_le_mul_of_nonneg_left data.oldSize (by dsimp [rate]; positivity)
    _ = rate t*R := by rw [eq₀,←mul_assoc,rate_double]
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_antitone data.short₀) rr
  have h₁ : rate (innerIndex k q)*A ≤ 16*(rate q*R) := calc
    _ = 16*((rate (2*a)*(2:ℝ)^a)*R) := by dsimp [A,innerIndex,a]; ring
    _ = 16*(rate a*R) := by rw [rate_double]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rate_antitone data.short₁) rr) (by norm_num)
  have unit : 1 ≤ rate q*R := data.expected.trans h₀
  have coef₀ : 0 ≤ 8*(k:ℝ)^2 := by positivity
  have bound : 8*(k:ℝ)^2*rate (outerIndex q)*n+8*(k:ℝ)^2*rate (innerIndex k q)*A+2 ≤
      entropyConstant k*(rate q*R) := by
    dsimp [entropyConstant]
    nlinarith only [mul_le_mul_of_nonneg_left h₀ coef₀,mul_le_mul_of_nonneg_left h₁ coef₀,unit]
  have ep : 0 ≤ entropyConstant k := by dsimp [entropyConstant]; positivity
  have qp : 0 ≤ rate q := by dsimp [rate]; positivity
  calc
    _ ≤ (entropyConstant k*(rate q*R))*(q:ℝ)^12 :=
      mul_le_mul bound data.logBound ln (mul_nonneg ep (mul_nonneg qp rr))
    _ = (entropyConstant k*R)*(rate q*(q:ℝ)^12) := by ring
    _ ≤ (entropyConstant k*R)*(1/(q:ℝ)) := mul_le_mul_of_nonneg_left data.decay (mul_nonneg ep rr)
    _ = _ := by ring

theorem pointwise {k n : ℕ} (hk : 3 ≤ k) (data : Ready k n) (good : ¬bad k 4 n) :
    1 ≤ ratio k n ∧ ratio k n ≤ 1+(8+2*entropyConstant k)*(1/(phase n:ℝ)) := by
  let q := phase n
  let R : ℝ := r k n
  let z := 1/(q:ℝ)
  let A := 16*(2:ℝ)^(lossIndex k q)*R
  let U := (1+8/(q:ℝ))*R
  have pay := entropy_payment data
  change _ ≤ entropyConstant k*z*R at pay
  have bound := twice_count (n:=n) (by omega : 1<k) (p:=rate (outerIndex q))
    (q:=rate (innerIndex k q)) (A:=A) (U:=U)
    (by dsimp [rate]; positivity) (by dsimp [rate]; positivity) (by dsimp [A,R]; positivity)
    data.small₀ data.small₁
    (fun _ inside cheap => coarse_size hk data.pos (by have := data.large; change 8≤q at this; omega)
      data.room₀ data.primes₀ data.err₀ inside cheap)
    (fun _ inside cheap => fine_size hk data.pos (Nat.log 2 n) q rfl rfl
      (by have := data.large; change 8≤q at this; omega) good data.room₁ data.window data.primes₁
      data.err₁ data.pad inside cheap)
  have rr : 0<R := (div_pos_iff_of_pos_right (by exact_mod_cast data.pos : 0<(n:ℝ))).mp
    ((exp_pos _).trans_le (behrend_density hk n data.pos))
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have den := mul_pos rr l2
  have e₀ : 0 ≤ entropyConstant k := by dsimp [entropyConstant]; positivity
  have z₀ : 0 ≤ z := by dsimp [z]; positivity
  have upper := bound.2.trans (add_le_add pay le_rfl)
  have boost := mul_le_mul_of_nonneg_left log_two_bounds.1 (show 0≤2*entropyConstant k*z*R by positivity)
  constructor
  · exact (le_div_iff₀ den).mpr (by simpa using bound.1)
  · apply (div_le_iff₀ den).mpr
    apply upper.trans
    change entropyConstant k*z*R+U*log 2 ≤ (1+(8+2*entropyConstant k)*z)*(R*log 2)
    have ui : U=(1+8*z)*R := by dsimp [U,z]; ring
    rw [ui]
    nlinarith only [boost]

theorem along_good {k : ℕ} (hk : 3≤k) :
    Tendsto (ratio k) ((atTop : Filter ℕ) ⊓ 𝓟 {n | ¬bad k 4 n}) (𝓝 1) := by
  let F := (atTop : Filter ℕ) ⊓ 𝓟 {n | ¬bad k 4 n}
  have restr : F ≤ atTop := inf_le_left
  have valid : ∀ᶠ n in F, ¬ bad k 4 n := (show F ≤ 𝓟 {n | ¬bad k 4 n} from inf_le_right)
    (by simp : ∀ᶠ n in 𝓟 {n | ¬bad k 4 n}, ¬bad k 4 n)
  have inv : Tendsto (fun n : ℕ => 1/(phase n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp phase_atTop)
  have right : Tendsto (fun n : ℕ => 1+(8+2*entropyConstant k)*(1/(phase n:ℝ))) F (𝓝 1) := by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=8+2*entropyConstant k)).mul (inv.mono_left restr))
  have bounds := ((eventually_ready hk).filter_mono restr).and valid |>.mono
    (fun n ⟨data,good⟩ => pointwise hk data good)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds right
    (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))

/-- A specific good set simultaneously has zero exceptional logarithmic
density and asymptotically sharp enumeration, for every arithmetic k ≥ 3. -/
theorem logarithmic_density_one {k : ℕ} (hk : 3≤k) :
    ∃ G : Set ℕ, Tendsto (fun X : ℕ => mass (fun n => n∉G) X/log (X:ℝ)) atTop (𝓝 0) ∧
      Tendsto (ratio k) ((atTop : Filter ℕ) ⊓ 𝓟 G) (𝓝 1) := by
  refine ⟨{n | ¬bad k 4 n},?_,along_good hk⟩
  simpa only [Set.mem_ofPred_eq,not_not] using behrend_moving hk

theorem every_tolerance {k : ℕ} (hk : 3≤k) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun X : ℕ => mass (fun n => ε ≤ |ratio k n-1|) X/log (X:ℝ)) atTop (𝓝 0) := by
  have narrow := (Metric.tendsto_nhds.mp (along_good hk)) ε hε
  rw [eventually_inf_principal] at narrow
  apply Erdos142MorrisThreshold.transfer (Q:=bad k 4) _ (behrend_moving hk)
  filter_upwards [narrow] with n h badE
  by_contra good
  have small := h good
  rw [Real.dist_eq] at small
  exact (not_lt_of_ge badE) small

#print axioms pointwise
#print axioms logarithmic_density_one
#print axioms every_tolerance
end Erdos142TwoRounds
