import GradesDiadicas
import Erdos142Product

/-! A single coarse prime-grid step costs only a fourth-root exponential
factor relative to the actual extremal size. The proof combines the
classical Behrend bound with the community's no-carry digit product.
https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/Erdos142Product.lean -/
namespace Erdos142TwoRounds
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid Erdos142CountingTransfer
set_option maxHeartbeats 1700000

def outerIndex (q : ℕ) := 16*q^6
def lossIndex (k q : ℕ) := 64*k*q^3
def innerIndex (k q : ℕ) := 2*lossIndex k q

theorem behrend_power {k n u : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (small : log (n:ℝ) ≤ (u:ℝ)^2) : (n:ℝ) ≤ (2:ℝ)^(8*u)*(r k n:ℝ) := by
  let A := (2:ℝ)^(8*u)
  have ap : 0<A := by dsimp [A]; positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have sq := sqrt_le_sqrt small
  rw [sqrt_sq (Nat.cast_nonneg u)] at sq
  have logA : 4*(u:ℝ) ≤ log A := by
    dsimp [A]; rw [log_pow]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg (α:=ℝ) u)]
  have inv : A⁻¹ ≤ density k n := calc
    _ = exp (-log A) := by rw [exp_neg,exp_log ap]
    _ ≤ exp (-4*sqrt (log (n:ℝ))) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := behrend_density hk n hn
  have scaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ nn).mp inv) ap.le
  simpa only [←mul_assoc,mul_inv_cancel₀ ap.ne',one_mul] using scaled

theorem log_dyadic {e u : ℕ} (bound : e ≤ u^2) : log (((2^e:ℕ):ℝ)) ≤ (u:ℝ)^2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have le : (e:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast bound
  exact (by simpa using mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg (α:=ℝ) e) :
    (e:ℝ)*log 2 ≤ e).trans le

theorem product_loss {k n q : ℕ} (hk : 3 ≤ k) (hn : 0<n) (hq : 0<q)
    (room : 4*(k*outerIndex q) ≤ Nat.log 2 n) :
    (n:ℝ)*density k (width (Nat.log 2 n) k (outerIndex q)) ≤
      4*(2:ℝ)^(lossIndex k q)*(r k n:ℝ) := by
  let j := Nat.log 2 n
  let a := 4*(k*outerIndex q)
  let m := width j k (outerIndex q)
  let s : ℕ := 2^(a-1)
  let u := 8*k*q^3
  have ap : 0<a := by dsimp [a,outerIndex]; positivity
  have mp : 0<(m:ℝ) := by dsimp [m,width]; positivity
  have id : 2*m*s=2^j := by
    change 2*2^(j-a)*2^(a-1)=2^j
    rw [show 2*2^(j-a)=(2:ℕ)^((j-a)+1) by rw [pow_succ,Nat.mul_comm],←pow_add]
    have le : a≤j := room
    congr 1; omega
  have cap : (2*s-1)*m ≤ n := calc
    _ ≤ (2*s)*m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 2*m*s := by ring
    _ = 2^j := id
    _ ≤ _ := Nat.pow_log_le_self 2 hn.ne'
  have prod : (r k s:ℝ)*(r k m:ℝ) ≤ r k n := by
    exact_mod_cast (ProgressionProduct.product_lower hk s m).trans (ProgressionProduct.maxCard_monotone k cap)
  have lo : a ≤ u^2 := calc
    _ = (64*q^6)*k := by dsimp [a,u,outerIndex]; ring
    _ ≤ (64*q^6)*(k*k) := Nat.mul_le_mul_left _ (Nat.le_mul_self k)
    _ = _ := by dsimp [u]; ring
  have digits := behrend_power hk (by dsimp [s]; positivity : 0<s)
    (log_dyadic ((Nat.sub_le a 1).trans lo))
  have coef : 8*u=lossIndex k q := by dsimp [u,lossIndex]; ring
  rw [coef] at digits
  have boundN : n ≤ 4*m*s := calc
    _ ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    _ = 4*m*s := by rw [pow_succ,←id]; ring
  have rr : 0 ≤ density k m := by unfold density; positivity
  calc
    (n:ℝ)*density k m ≤ (4*(m:ℝ)*s)*density k m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast boundN) rr
    _ = 4*((s:ℝ)*(r k m:ℝ)) := by unfold density; field_simp <;> ring
    _ ≤ 4*(((2:ℝ)^(lossIndex k q)*(r k s:ℝ))*(r k m:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right digits (Nat.cast_nonneg _)) (by norm_num)
    _ ≤ _ := by
      have scaled := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 4*(2:ℝ)^(lossIndex k q))
      simpa only [mul_assoc] using scaled

theorem coarse_size {k n q : ℕ} (hk : 3 ≤ k) (hn : 0<n) (hq : 0<q)
    (room : 4*(k*outerIndex q) ≤ Nat.log 2 n) (enough : 8 ≤ k*outerIndex q)
    (err : (Nat.log 2 n:ℝ)*rate (outerIndex q) ≤ 1/2)
    {B : Finset ℕ} (inside : B ⊆ Icc 1 n) (cheap : Cheap k (rate (outerIndex q)) B) :
    (B.card:ℝ) ≤ 16*(2:ℝ)^(lossIndex k q)*(r k n:ℝ) := by
  let X := (n:ℝ)*density k (width (Nat.log 2 n) k (outerIndex q))
  have X₀ : 0 ≤ X := by dsimp [X,density]; positivity
  have raw := rounded_grid (by omega : 1<k) hn enough room inside cheap
  have cap := product_loss hk hn hq room
  change X ≤ _ at cap
  change _ ≤ (1+rate (outerIndex q))*X at raw
  have upper : rate (outerIndex q) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have left := mul_le_mul_of_nonneg_left (sub_le_sub_left err 1) (Nat.cast_nonneg (α:=ℝ) B.card)
  have right := mul_le_mul_of_nonneg_right (add_le_add le_rfl upper : 1+rate (outerIndex q) ≤ 1+1) X₀
  linarith only [left,raw,right,cap]

#print axioms product_loss
#print axioms coarse_size
end Erdos142TwoRounds
