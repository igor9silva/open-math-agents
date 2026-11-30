import MultiplicidadeDosSaltos
import DensidadeRankin

/-! A one-sided density test for the typical gap between consecutive
progression lengths. Rankin's lower bound is needed only at length k+1.
The shorter length enters solely through the count of increments. -/
namespace Erdos142Adjacent
open Erdos142Seven Erdos142MixedPlateau Erdos142ScaleLoss Erdos142Rankin Real
set_option maxHeartbeats 2400000

def cubicGap (u : ℕ) := 2^(2*u^3-(30*u+1))

theorem rankin_tail {k u : ℕ} (hk : 5≤k) (hu : 1≤u) :
    2^(2*u^3) ≤ 2^(30*u)*r k (2^(2*u^3)) := by
  let t:ℕ:=2^(2*u^3)
  let g:ℝ:=(2:ℝ)^(30*u)
  have tn : 0<t := Nat.two_pow_pos _
  have tp : 0<(t:ℝ) := by exact_mod_cast tn
  have gp : 0<g := by dsimp [g];positivity
  have dp:=(exp_pos _).trans_le (behrend_density (by omega : 3≤k) t tn)
  have loss:=dyadic_rankin hk u hu
  change -log (density k t) ≤ 15*(u:ℝ) at loss
  have half : (1:ℝ)/2 ≤ log 2 := by
    have l:=one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at l ⊢;linarith
  have price : 15*(u:ℝ) ≤ log g := by
    dsimp [g];rw [log_pow];push_cast
    nlinarith only [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) u)]
  have inv : g⁻¹ ≤ density k t := calc
    _ = exp (-log g) := by rw [exp_neg,exp_log gp]
    _ ≤ exp (log (density k t)) := exp_le_exp.mpr (by linarith only [loss,price])
    _ = _ := exp_log dp
  have h:=mul_le_mul_of_nonneg_left ((le_div_iff₀ tp).mp inv) gp.le
  rw [←mul_assoc,mul_inv_cancel₀ gp.ne',one_mul] at h
  change (t:ℝ) ≤ (2:ℝ)^(30*u)*(r k t:ℝ) at h
  exact_mod_cast h

/-- With a tail of density at least 1/g, the cost of the initial endpoints
and the cost of all later increments can be paid separately. -/
theorem typical_from_tail {k t g m X s : ℕ} (hk : 1 < k) (mp : 0 < m)
    (split : t=g*(2*m)) (tail : m+m≤r (k+1) t)
    (initial : 4*s*t≤X) (increments : 8*s*g*r k (k*X)≤X) (B a : ℕ) :
    (gapWindow k m B X).card*s≤X ∧ (mixedWindow k a m B X).card*s≤X := by
  let R:=r k (k*X)
  have mono : r k X≤R := ProgressionProduct.maxCard_monotone k (Nat.le_mul_of_pos_left X (by omega))
  have wk : r k (w₂ k X)≤R := ProgressionProduct.maxCard_monotone k (length_color_cap hk X)
  have pay {E v : ℕ} (vR : v≤R) (bill : E*m ≤ 2*t*(m+v)) : E*s≤X := by
    have base : E ≤ 2*t+4*g*v := by
      apply Nat.le_of_mul_le_mul_right (c:=m) _ mp
      apply bill.trans_eq
      rw [split];ring
    have tax : 8*s*g*v≤X := (Nat.mul_le_mul_left _ vR).trans increments
    have both:=Nat.add_le_add initial tax
    have cap : (2*t+4*g*v)*s*2≤X*2 := by
      calc
        _ = 4*s*t+8*s*g*v := by ring
        _ ≤ X+X := both
        _ = X*2 := by omega
    have lim:=Nat.le_of_mul_le_mul_right cap (by decide : 0<2)
    exact (Nat.mul_le_mul_right s base).trans lim
  exact ⟨pay mono (weighted_gap_window hk tail B X),pay wk (weighted_mixed_window hk tail B a X)⟩

/-- At the scale u, the gap has a cubic exponent. Both exceptional fractions
are at most 2^(-q), uniformly in the location and in the additional colors. -/
theorem typical_cubic {k u q X : ℕ} (hk : 4≤k) (hu : 4≤u)
    (initial : 2^(2*u^3+q+2)≤X) (increments : 2^(30*u+q+3)*r k (k*X)≤X) (B a : ℕ) :
    (gapWindow k (cubicGap u) B X).card*2^q≤X ∧
    (mixedWindow k a (cubicGap u) B X).card*2^q≤X := by
  let t:ℕ:=2^(2*u^3)
  let g:ℕ:=2^(30*u)
  let m:=cubicGap u
  have fit : 30*u+1≤2*u^3 := by
    have sq : 16≤u^2 := by nlinarith only [Nat.mul_le_mul hu hu]
    nlinarith only [Nat.mul_le_mul_right u sq,hu]
  have prod : t=g*(2*m) := by
    change 2^(2*u^3)=2^(30*u)*(2*2^(2*u^3-(30*u+1)))
    rw [show 2*2^(2*u^3-(30*u+1))=2^(1+(2*u^3-(30*u+1))) by rw [pow_add,pow_one],←pow_add]
    congr 1;omega
  have rich:=rankin_tail (by omega : 5≤k+1) (by omega : 1≤u)
  change t≤g*r (k+1) t at rich
  have gp : 0<g := Nat.two_pow_pos _
  have tail:=Nat.le_of_mul_le_mul_left (prod.symm.le.trans rich) gp
  have large : m+m≤r (k+1) t := by omega
  apply typical_from_tail (t:=t) (g:=g) (m:=m) (by omega) (Nat.two_pow_pos _) prod large _ _ B a
  · change 2^2*2^q*2^(2*u^3)≤X
    rwa [←pow_add,←pow_add,show 2+q+2*u^3=2*u^3+q+2 by omega]
  · change 2^3*2^q*2^(30*u)*r k (k*X)≤X
    rwa [←pow_add,←pow_add,show 3+q+30*u=30*u+q+3 by omega]

#print axioms rankin_tail
#print axioms typical_from_tail
#print axioms typical_cubic
end Erdos142Adjacent
