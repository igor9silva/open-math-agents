import Mathlib

/-! Hoeffding's elementary Bernoulli log-moment bound, written in the
activity parametrization used by the progression-free partition function. -/
namespace Erdos142WeightedCounting
open Set Real
set_option maxHeartbeats 1300000

theorem bernoulli_log_mgf {w : ℝ} (hw : 0≤w) (t : ℝ) :
    log (1+w*exp t)-log (1+w) ≤ (w/(1+w))*t+t^2/8 := by
  let p := w/(1+w)
  let y := fun x : ℝ => w*exp x
  let g := fun x : ℝ => p*x+x^2/8-log (1+y x)
  let d := fun x : ℝ => p+x/4-y x/(1+y x)
  have yp (x : ℝ) : 0 < 1+y x := by dsimp [y]; positivity
  have dy (x : ℝ) : HasDerivAt y (y x) x := (hasDerivAt_exp x).const_mul w
  have dg (x : ℝ) : HasDerivAt g (d x) x := by
    have sq := ((hasDerivAt_id x).pow 2).div_const 8
    have logd := ((dy x).const_add 1).log (yp x).ne'
    have result := (((hasDerivAt_id x).const_mul p).add sq).sub logd
    have eq : d x = p*1+((2:ℕ):ℝ)*(id x)^((2:ℕ)-1)*1/8 - y x/(1+y x) := by
      simp [d]; ring
    rw [eq]
    exact result
  let dd := fun x : ℝ => (1:ℝ)/4-y x/(1+y x)^2
  have d₂ (x : ℝ) : HasDerivAt d (dd x) x := by
    have frac := (dy x).div ((dy x).const_add 1) (yp x).ne'
    have result := (((hasDerivAt_id x).div_const 4).const_add p).sub frac
    have eq : dd x = 1/4-(y x*(1+y x)-y x*y x)/(1+y x)^2 := by
      dsimp [dd]; ring
    rw [eq]
    exact result
  have incr : Monotone d := monotone_of_hasDerivAt_nonneg d₂ (by
    intro x
    change 0 ≤ 1/4-y x/(1+y x)^2
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (sq_pos_of_pos (yp x))).mpr
    nlinarith only [sq_nonneg (1-y x)])
  have d0 : d 0=0 := by simp [d,y,p]
  have min := isMinOn_univ_of_deriv (dg 0).continuousAt
    (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
    (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
    (fun x hx => ((dg x).deriv.le.trans (incr (le_of_lt hx))).trans_eq d0)
    (fun x hx => d0.symm.le.trans ((incr (le_of_lt hx)).trans_eq (dg x).deriv.symm))
  have bound : g 0 ≤ g t := min (mem_univ t)
  norm_num [g,y] at bound
  change _ ≤ p*t+t^2/8
  linarith

#print axioms bernoulli_log_mgf
end Erdos142WeightedCounting
