import CriterioNaEscalaLogaritmica

/-! Explicit ordinary-grid bounds for arbitrary dyadic cover rates
and target precisions. Every constant in the grid-width condition is visible. -/
namespace Erdos142NearScale
open Finset Real Erdos142Seven Erdos142ScaleLoss Erdos142CountingTransfer Erdos142ContainerFamilies
  Erdos142DyadicGrid Erdos142LargePrimes
set_option maxHeartbeats 2200000

theorem grid_at_rate {k n m b h : ℕ} (hk : 1<k) (hn : 0<n) (hm : 0 < m) (bp : 0<b)
    (width : 2^(18+2*b+h*(k-1))*levelPlus n*m≤n)
    {B : Finset ℕ} (sub : B⊆Icc 1 n) (cheap : Cheap k (rate h) B) :
    (B.card:ℝ)≤(1+4*rate b)*((n:ℝ)*density k m) := by
  let e := h*(k-1)
  let K : ℕ := 2^(16+b+e)
  let a := gridExponent K n
  let D : ℝ := (2:ℝ)^(2*a)
  let q := levelPlus n
  let p := rate h
  let η := rate b
  have pp : 0<p := by dsimp [p,rate]; positivity
  have ep : 0<η := by dsimp [η,rate]; positivity
  have pu : p≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have eu : η≤1/2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 1≤b by omega)
  have lower : 4^8≤K := (by decide : 4^8≤(2:ℕ)^16).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have rng := grid_step_range (n:=n) (lt_of_lt_of_le (by decide : 0<4^8) lower)
  have dlo : (K:ℝ)*q≤D := by dsimp [q,D,a,levelPlus]; exact_mod_cast rng.1
  have dhi : D≤4*((K:ℝ)*q) := by dsimp [q,D,a,levelPlus]; exact_mod_cast rng.2
  have id : (K:ℝ)*η*p^(k-1)=(2:ℝ)^16 := by
    dsimp [K,η,p,rate,e]
    push_cast
    rw [pow_add,pow_add,pow_mul,one_div_pow]; field_simp
  have jq : (Nat.log 2 n:ℝ)≤q := by dsimp [q,levelPlus]; push_cast; linarith
  have dl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dlo ep.le) (pow_nonneg pp.le (k-1))
  have big : 8*(Nat.log 2 n:ℝ)≤η*D*p^(k-1) := by
    have kq := congrArg (fun z:ℝ => z*(q:ℝ)) id
    nlinarith only [kq,jq,dl,Nat.cast_nonneg (α:=ℝ) q]
  have fact : 4*K*2^b=2^(18+2*b+h*(k-1)) := by
    change (2:ℕ)^2*2^(16+b+e)*2^b=_
    rw [←pow_add,←pow_add]; congr 1; dsimp [e]; omega
  have nat : (4*K*q*m)*2^b≤n := calc
      _ = (4*K*2^b)*q*m := by ring
      _ ≤ n := by rw [fact]; exact width
  have bound : 4*((K:ℝ)*q)*(m:ℝ)≤η*n := by
    dsimp only [η,rate]
    rw [one_div,mul_comm ((2:ℝ)^b)⁻¹,←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (show 4*(K*q)*m*2^b≤n from (le_of_eq (by ring)).trans nat)
  have pad := (mul_le_mul_of_nonneg_right dhi (Nat.cast_nonneg (α:=ℝ) m)).trans bound
  exact near_grid hk hn hm (exponent_large lower) pp pu ep eu big pad sub cheap

theorem refine_at_precision {k n m b h : ℕ} (hk : 1<k) (hn : 0<n) (hm : 0 < m) (bp : 0<b)
    {H A : ℝ} (old : Budget k n H A) (small : rate h≤1/(8*(k:ℝ)^2))
    (width : 2^(18+2*b+h*(k-1))*levelPlus n*m≤n) :
    Budget k n (H+A*rate h*(1+8*(k:ℝ)^2*h)) ((1+4*rate b)*((n:ℝ)*density k m)) :=
  refine_rate hk old small (fun _ sub cheap => grid_at_rate hk hn hm bp width sub cheap)

#print axioms grid_at_rate
#print axioms refine_at_precision
end Erdos142NearScale
