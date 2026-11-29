import RecipientesDeTamanhoExtremo
import CaudaDeBernoulli

/-! A uniform exponential tail for all nonnegative activities. The case w=1
recovers typical size r/2 from Pollard and Codex; w may also vary with n. -/
namespace Erdos142WeightedCounting
open Finset Filter Real Erdos142Seven Erdos142Counting Erdos142SizeProfile Erdos142TwoRounds
  Erdos142MovingWindows Erdos142DyadicMass Erdos142LogDensity
open scoped Topology
set_option maxHeartbeats 2200000

noncomputable def occupation (w : ℝ) := w/(1+w)

noncomputable def outsideMass (k n : ℕ) (w ε : ℝ) : ℝ :=
  ∑ A ∈ family k n, if ε*(r k n:ℝ) ≤ |(A.card:ℝ)-occupation w*(r k n:ℝ)| then w^A.card else 0

noncomputable def tailProbability (k n : ℕ) (w ε : ℝ) : ℝ :=
  outsideMass k n w ε / partition k n w

private theorem tilt_identity (w t c : ℝ) (s : ℕ) :
    exp c*(w*exp t)^s = w^s*exp (c+(s:ℝ)*t) := by
  rw [mul_pow,←exp_nat_mul,exp_add]; ring

theorem tilt_tails (k n : ℕ) {w t : ℝ} (hw : 0≤w) (ht : 0≤t) (ε : ℝ) :
    let R : ℝ := r k n
    let p := occupation w
    outsideMass k n w ε ≤ exp (-t*((p+ε)*R))*partition k n (w*exp t)+
      exp (t*((p-ε)*R))*partition k n (w*exp (-t)) := by
  classical
  let R : ℝ := r k n
  let p := occupation w
  change _ ≤ exp (-t*((p+ε)*R))*_+exp (t*((p-ε)*R))*_
  unfold outsideMass partition
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro A _
  rw [tilt_identity,tilt_identity,←mul_add]
  let a := -t*((p+ε)*R)+(A.card:ℝ)*t
  let b := t*((p-ε)*R)+(A.card:ℝ)*(-t)
  change (if ε*R≤|(A.card:ℝ)-p*R| then w^A.card else 0) ≤ w^A.card*(exp a+exp b)
  split
  · rename_i bad
    have one : 1 ≤ exp a+exp b := by
      by_cases high : 0≤(A.card:ℝ)-p*R
      · rw [abs_of_nonneg high] at bad
        have val : 0≤a := by
          dsimp [a]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr bad)]
        linarith only [one_le_exp_iff.mpr val,(exp_pos b).le]
      · rw [abs_of_neg (lt_of_not_ge high)] at bad
        have val : 0≤b := by
          dsimp [b]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr bad)]
        linarith only [one_le_exp_iff.mpr val,(exp_pos a).le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (pow_nonneg hw A.card)
  · positivity

theorem tilted_partition {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n)
    {w : ℝ} (hw : 0≤w) (t c : ℝ) :
    exp c*partition k n (w*exp t) ≤
      partition k n w*exp (c+(r k n:ℝ)*(occupation w*t+t^2/8+profileError k n)) := by
  have wt := mul_nonneg hw (exp_pos t).le
  have zpos {x : ℝ} (hx : 0≤x) : 0<partition k n x :=
    (pow_pos (by linarith : 0<1+x) _).trans_le (partition_lower (by omega : 1<k) hx)
  apply (log_le_log_iff (mul_pos (exp_pos _) (zpos wt)) (mul_pos (zpos hw) (exp_pos _))).mp
  rw [log_mul (exp_pos _).ne' (zpos wt).ne',log_exp,log_mul (zpos hw).ne' (exp_pos _).ne',log_exp]
  have upper := (uniform_partition hk data good wt).2
  have lower := (uniform_partition hk data good hw).1
  have mgf := bernoulli_log_mgf hw t
  change _ ≤ occupation w*t+t^2/8 at mgf
  nlinarith only [upper,lower,mul_le_mul_of_nonneg_left mgf (Nat.cast_nonneg (α:=ℝ) (r k n))]

theorem exponential_tails {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n)
    {w ε : ℝ} (hw : 0≤w) (he : 0≤ε) :
    tailProbability k n w ε ≤ 2*exp ((r k n:ℝ)*(profileError k n-2*ε^2)) := by
  let t := 4*ε
  let p := occupation w
  let R : ℝ := r k n
  let e := profileError k n
  have zpos : 0<partition k n w := (pow_pos (by linarith : 0<1+w) _).trans_le
    (partition_lower (by omega : 1<k) hw)
  have tails := tilt_tails k n hw (show 0≤t by dsimp [t]; positivity) ε
  have plus := tilted_partition hk data good hw t (-t*((p+ε)*R))
  have minus := tilted_partition hk data good hw (-t) (t*((p-ε)*R))
  have a : -t*((p+ε)*R)+R*(p*t+t^2/8+e)=R*(e-2*ε^2) := by dsimp [t]; ring
  have b : t*((p-ε)*R)+R*(p*(-t)+(-t)^2/8+e)=R*(e-2*ε^2) := by dsimp [t]; ring
  change _ ≤ partition k n w*exp (-t*((p+ε)*R)+R*(p*t+t^2/8+e)) at plus
  change _ ≤ partition k n w*exp (t*((p-ε)*R)+R*(p*(-t)+(-t)^2/8+e)) at minus
  rw [a] at plus
  rw [b] at minus
  exact (div_le_iff₀ zpos).mpr ((tails.trans (add_le_add plus minus)).trans_eq (by dsimp [R,e]; ring))

theorem uniform_tails {k : ℕ} (hk : 3≤k) :
    ∃ G : Set ℕ, Tendsto (fun X : ℕ => mass (fun n => n∉G) X/log (X:ℝ)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in (atTop ⊓ 𝓟 G), ∀ w : ℝ, 0≤w →
        tailProbability k n w ε ≤ 2*exp (-ε^2*(r k n:ℝ)) := by
  refine ⟨{n | ¬bad k 4 n},?_,?_⟩
  · simpa only [Set.mem_ofPred_eq,not_not] using behrend_moving hk
  · intro ε he
    rw [eventually_inf_principal]
    filter_upwards [eventually_ready hk,(limiting_error k).eventually_lt_const (sq_pos_of_pos he)] with n d h g w hw
    apply (exponential_tails hk d g hw he.le).trans
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) (r k n))]

#print axioms exponential_tails
#print axioms uniform_tails
end Erdos142WeightedCounting
