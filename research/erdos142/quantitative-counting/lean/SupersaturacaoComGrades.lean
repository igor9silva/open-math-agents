import PrimosParaGrades
import CoberturaDePollard

/-! Pollard's boundary-free grid estimate proves the supersaturation input
at the rounded Morris--Ortega--Rué scale. Only the abstract hypergraph
container theorem is needed for the density-one counting result below. -/
namespace Erdos142GridSupersaturation
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142Rankin
  Erdos142MorrisThreshold Erdos142CountingTransfer Erdos142FingerprintEntropy
  Erdos142PollardGrid Erdos142GridPrimes Erdos142DyadicMass
open scoped Topology
set_option maxHeartbeats 2100000

private theorem poly_decay (a : ℕ) (b C : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => C*(Erdos142GridPrimes.radius n)^a*exp (-b*Erdos142GridPrimes.radius n)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a:ℝ) b hb).comp radius_atTop
  simpa only [Function.comp_def,rpow_natCast,mul_zero,mul_assoc] using (tendsto_const_nhds (x:=C)).mul h

private theorem parameters {k : ℕ} (hk : 1 ≤ k) : ∀ᶠ n : ℕ in atTop,
    (primes n).Nonempty ∧ probability k n ≤ 1 ∧ 0 < delta n ∧ delta n ≤ 1 ∧
    (cutoff n:ℝ)*(inner n:ℝ)/(n:ℝ) ≤ delta n/8 ∧
    (Nat.log 2 n:ℝ)/(((primes n).card:ℝ)*(probability k n)^(k-1)) ≤ delta n/8 := by
  have ll := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [radius_atTop.eventually_ge_atTop 64,ll.eventually_ge_atTop 8,
    (poly_decay 2 (1/2) 1 (by norm_num)).eventually_lt_const (by norm_num : (0:ℝ) < 1),
    (poly_decay 5 (1/4) 8 (by norm_num)).eventually_lt_const (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop 2] with n large logs a₂ a₅ hn
  let y := Erdos142GridPrimes.radius n
  change 64 ≤ y at large
  change 8 ≤ log (log (n:ℝ)) at logs
  have yp : 0 < y := by linarith only [large]
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lp := log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
  have llp : 0 < log (log (n:ℝ)) := by linarith only [logs]
  have square : y^2=log (n:ℝ) := sq_sqrt lp.le
  have cmp : log (log (n:ℝ)) ≤ y^2 := by linarith only [log_le_sub_one_of_pos lp,square]
  have size := many n large
  have non : (primes n).Nonempty := card_pos.mp (by
    have pos := (div_pos (exp_pos _) (by positivity : 0 < 4*y)).trans_le size
    exact_mod_cast pos)
  have q₁ : probability k n ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by change -y ≤ 0; linarith) (by positivity))
  have dp : 0 < delta n := div_pos (by norm_num) llp
  have du : delta n ≤ 1 := (div_le_one llp).mpr logs
  refine ⟨non,q₁,dp,du,?_,?_⟩
  · apply (padded_error (by omega : 0 < n)).trans
    rw [show delta n/8=1/log (log (n:ℝ)) by unfold delta; ring]
    apply (le_div_iff₀ llp).mpr
    have step := mul_le_mul_of_nonneg_left cmp (exp_pos (-y/2)).le
    change 1*y^2*exp (-(1/2)*y) < 1 at a₂
    rw [show -(1/2:ℝ)*y= -y/2 by ring] at a₂
    nlinarith only [step,a₂]
  · apply (step_count_error hk hn large).trans
    rw [show delta n/8=1/log (log (n:ℝ)) by unfold delta; ring]
    apply (le_div_iff₀ llp).mpr
    have step := mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ 8*y^3*exp (-y/4))
    change 8*y^5*exp (-(1/4)*y) < 1 at a₅
    rw [show -(1/4:ℝ)*y= -y/4 by ring] at a₅
    nlinarith only [step,a₅]

private theorem impossible {r b X a e δ : ℝ} (rpos : 0 < r) (X₀ : 0 ≤ X)
    (dp : 0 < δ) (du : δ ≤ 1) (smallA : a ≤ δ/8) (smallE : e ≤ δ/8)
    (large : (1+δ)*r ≤ b) (smooth : (1-δ/8)*X ≤ r) (grid : b*(1-e) ≤ (1+a)*X) :
    False := by
  let t := 1-δ/8
  have tp : 0 < t := by dsimp [t]; linarith
  have δ₀ : 0 ≤ 1+δ := by linarith
  have b₀ : 0 ≤ b := (mul_nonneg δ₀ rpos.le).trans large
  have lhs : (1+δ)*r*t ≤ b*(1-e) := mul_le_mul large (sub_le_sub_left smallE 1) tp.le b₀
  have bound : (1+δ)*r*t*t ≤ (1+δ/8)*r := calc
    _ ≤ ((1+a)*X)*t := mul_le_mul_of_nonneg_right (lhs.trans grid) tp.le
    _ ≤ ((1+δ/8)*X)*t := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [smallA]) X₀) tp.le
    _ = (1+δ/8)*(t*X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left smooth (by positivity)
  have diff : 1-δ/4 ≤ t^2 := by dsimp [t]; nlinarith only [sq_nonneg δ]
  have mult := mul_le_mul_of_nonneg_left diff δ₀
  have growth : 1+δ/8 < (1+δ)*t^2 := by
    nlinarith only [mult,dp,mul_nonneg dp.le (sub_nonneg.mpr du)]
  nlinarith only [bound,mul_lt_mul_of_pos_right growth rpos]

theorem supersaturation {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ¬ fails k n → SupersaturationAt k n := by
  filter_upwards [parameters (by omega : 1 ≤ k),eventually_ge_atTop 4] with n params hn valid
  obtain ⟨non,q₁,dp,du,smallA,smallE⟩ := params
  intro B insideB large cheap
  let m := inner n
  let D := cutoff n
  let P := primes n
  let q := probability k n
  let X := (n:ℝ)*density k m
  let a := (D:ℝ)*(m:ℝ)/(n:ℝ)
  let e := (Nat.log 2 n:ℝ)/((P.card:ℝ)*q^(k-1))
  let z := (n:ℝ)+(D:ℝ)*m
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mp : 0 < (m:ℝ) := by
    have pos := (show 0 < 2^(Nat.log 2 n-8*(Erdos142MovingWindows.scale (Nat.log 2 n))^6) by positivity).trans_le
      (inner_window hn).1
    exact_mod_cast pos
  have zp : 0 < z := by dsimp [z]; positivity
  have positive := (exp_pos _).trans_le (behrend_density hk n (by omega))
  have rr : 0 < (r k n:ℝ) := (div_pos_iff_of_pos_right nn).mp positive
  have X₀ : 0 ≤ X := by dsimp [X,density]; positivity
  have smooth : (1-delta n/8)*X ≤ r k n := by
    have norm := le_of_not_gt valid
    change (1-1/log (log (n:ℝ)))*density k m ≤ density k n at norm
    have h := mul_le_mul_of_nonneg_right norm nn.le
    have id : density k n*(n:ℝ)=(r k n:ℝ) := div_mul_cancel₀ _ nn.ne'
    rw [id] at h
    apply le_trans (le_of_eq _) h
    dsimp [X,delta]; ring
  have grid := grid_estimate (m:=m) (k:=k) (by omega) (by omega : 0 < n) P non
    (fun _ h => Nat.prime_of_mem_primesLE h) (fun _ h => Nat.le_of_mem_primesLE h)
    B insideB (exp_pos _) q₁ cheap
  change (m:ℝ)/z*B.card*(1-e) ≤ r k m at grid
  have bound : (m:ℝ)*B.card*(1-e) ≤ (r k m:ℝ)*z := (div_le_iff₀ zp).mp
    (show (m:ℝ)*B.card*(1-e)/z ≤ r k m from (le_of_eq (by ring)).trans grid)
  have conclude : (B.card:ℝ)*(1-e) ≤ (1+a)*X := calc
    _ = (m:ℝ)*B.card*(1-e)/m := by field_simp
    _ ≤ ((r k m:ℝ)*z)/m := div_le_div_of_nonneg_right bound mp.le
    _ = _ := by dsimp [X,a,z,density]; field_simp <;> ring
  exact impossible rr X₀ dp du smallA smallE large smooth conclude

/-- Only the general Campos--Samotij container assertion remains an input. -/
theorem count_from_containers {k : ℕ} (hk : 5 ≤ k)
    (containers : ∀ᶠ n : ℕ in atTop, ContainersAt k n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => mass (fun n => ε ≤ |ratio k n-1|) X/log (X:ℝ)) atTop (𝓝 0) :=
  typical_count hk containers (supersaturation (by omega)) hε

#print axioms supersaturation
#print axioms count_from_containers
end Erdos142GridSupersaturation
