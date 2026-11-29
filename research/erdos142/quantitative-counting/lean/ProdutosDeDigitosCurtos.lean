import ParametrosDeDuasRodadas

/-! A uniform version of the product estimate with a freely chosen grid width.
It makes repeated refinements possible all the way down to a polylogarithmic
ratio between the ambient interval and the last grid. -/
namespace Erdos142RepeatedGrids
open Finset Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid
  Erdos142TwoRounds Erdos142CountingTransfer
set_option maxHeartbeats 1600000

theorem digit_loss {k n h u : ℕ} (hk : 3≤k) (hn : 0<n) (hp : 0<h)
    (room : 4*(k*h)≤Nat.log 2 n) (square : 4*(k*h)≤u^2) :
    (n:ℝ)*density k (width (Nat.log 2 n) k h) ≤ 4*(2:ℝ)^(8*u)*(r k n:ℝ) := by
  let j := Nat.log 2 n
  let a := 4*(k*h)
  let m := width j k h
  let s : ℕ := 2^(a-1)
  have ap : 0<a := by dsimp [a]; positivity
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
  have digits := behrend_power hk (by dsimp [s]; positivity : 0<s)
    (log_dyadic ((Nat.sub_le a 1).trans square))
  have boundN : n ≤ 4*m*s := calc
    _ ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    _ = 4*m*s := by rw [pow_succ,←id]; ring
  have rr : 0 ≤ density k m := by unfold density; positivity
  calc
    (n:ℝ)*density k m ≤ (4*(m:ℝ)*s)*density k m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast boundN) rr
    _ = 4*((s:ℝ)*(r k m:ℝ)) := by unfold density; field_simp <;> ring
    _ ≤ 4*(((2:ℝ)^(8*u)*(r k s:ℝ))*(r k m:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right digits (Nat.cast_nonneg _)) (by norm_num)
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left prod (by positivity : 0≤4*(2:ℝ)^(8*u))

theorem square_parent {k n t : ℕ} (hk : 3≤k) (hn : 0<n) (tbig : 128*k≤t)
    (room : 128*k*t≤Nat.log 2 n) (err : (Nat.log 2 n:ℝ)*rate (32*t) ≤ 1/2)
    {B : Finset ℕ} (inside : B⊆Icc 1 n) (cheap : Cheap k (rate (32*t)) B) :
    (B.card:ℝ) ≤ 16*(2:ℝ)^(8*t)*(r k n:ℝ) := by
  have tp : 0<t := by omega
  have id : 4*(k*(32*t))=128*k*t := by ring
  have large : 8≤k*(32*t) := by nlinarith only [Nat.mul_le_mul hk (show 1≤t by omega)]
  have grid := rounded_grid (by omega : 1<k) hn large (id ▸ room) inside cheap
  have prod := digit_loss hk hn (by positivity : 0<32*t) (id ▸ room)
    (show 4*(k*(32*t))≤t^2 by rw [id,pow_two]; exact Nat.mul_le_mul_right _ tbig)
  let X := (n:ℝ)*density k (width (Nat.log 2 n) k (32*t))
  change (B.card:ℝ)*_ ≤ (1+rate (32*t))*X at grid
  change X ≤ _ at prod
  have x₀ : 0≤X := by dsimp [X,density]; positivity
  have unit : rate (32*t) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have left := mul_le_mul_of_nonneg_left (sub_le_sub_left err 1) (Nat.cast_nonneg (α:=ℝ) B.card)
  have right := mul_le_mul_of_nonneg_right (add_le_add le_rfl unit : 1+rate (32*t) ≤ 1+1) x₀
  linarith only [left,grid,right,prod]

theorem initial_parent {k n t : ℕ} (hk : 3≤k) (hn : 0<n) (tbig : 128*k≤t)
    (before : Nat.log 2 n < 128*k*t) : (n:ℝ) ≤ (2:ℝ)^(8*t)*(r k n:ℝ) := by
  have cap := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  apply behrend_power hk hn
  have cast : (n:ℝ) ≤ ((2^(Nat.log 2 n+1):ℕ):ℝ) := by exact_mod_cast cap.le
  apply (log_le_log (by exact_mod_cast hn) cast).trans
  exact log_dyadic ((by omega : Nat.log 2 n+1≤128*k*t).trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ tbig))

#print axioms square_parent
#print axioms initial_parent
end Erdos142RepeatedGrids
