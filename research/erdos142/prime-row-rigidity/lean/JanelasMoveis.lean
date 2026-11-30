import OrcamentoMovel

/-! A dyadic stage of size q^12 controls all pairs in backwards windows of
width 8*q^h exponents, with a relative tolerance 1/q. The same argument
handles the Behrend pair (h,a)=(4,6) and the Rankin pair (6,4). -/
namespace Erdos142MovingWindows
open Finset Real Filter Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142MovingBudget Erdos142DyadicMass
open scoped Topology
set_option maxHeartbeats 2400000

def scale (j : ℕ) := 2^(Nat.log 4096 j+1)

def bad (k h n : ℕ) : Prop :=
  let j := Nat.log 2 n
  let q := scale j
  ∃ m : ℕ, 2^(j-8*q^h) ≤ m ∧ m ≤ n ∧ density k n ≤ (1-1/(q:ℝ))*density k m

private theorem margin {q : ℕ} (hq : 2 ≤ q) :
    (1+1/(2:ℝ)^(8*q))^2*(1-1/(q:ℝ)) ≤ exp (-(1/(4*(q:ℝ)))) := by
  have q₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have one : 1/(q:ℝ) ≤ 1 := (div_le_one q₀).mpr (by exact_mod_cast (show 1 ≤ q by omega))
  have many : 8*q ≤ 2^(8*q) := (show 8*q < 2^(8*q) from Nat.lt_two_pow_self).le
  have eight : 8*(q:ℝ) ≤ (2:ℝ)^(8*q) := by exact_mod_cast many
  let x := 1/(2:ℝ)^(8*q)
  have x₀ : 0 ≤ x := by dsimp [x]; positivity
  have small : x ≤ 1/(8*(q:ℝ)) := one_div_le_one_div_of_le (by positivity) eight
  have eighth : 8*(1/(8*(q:ℝ)))=1/(q:ℝ) := by field_simp
  have quarters : 4*(1/(4*(q:ℝ)))=1/(q:ℝ) := by field_simp
  have x₁ : x ≤ 1 := by linarith only [small,eighth,one]
  have square : (1+x)^2 ≤ 1+3*x := by nlinarith only [mul_nonneg x₀ (sub_nonneg.mpr x₁)]
  have bound := mul_le_mul_of_nonneg_right square (sub_nonneg.mpr one)
  have expBound := add_one_le_exp (-(1/(4*(q:ℝ))))
  change (1+x)^2*(1-1/(q:ℝ)) ≤ _
  nlinarith only [bound,expBound,small,eighth,quarters,mul_nonneg x₀ (by positivity : 0 ≤ 1/(q:ℝ))]

private theorem stage_eq (t : ℕ) : (2^(t+1):ℕ)^12=4096^(t+1) := by
  rw [←pow_mul,Nat.mul_comm (t+1) 12,pow_mul]
  rfl

private theorem scale_le {j t : ℕ} (bound : j < (2^(t+1):ℕ)^12) : scale j ≤ 2^(t+1) := by
  rw [stage_eq] at bound
  have x := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero t) bound
  exact Nat.pow_le_pow_right (by decide) (show Nat.log 4096 j+1 ≤ t+1 by omega)

private theorem detect {k h t j : ℕ} (q : ℕ) (eq : q=2^(t+1))
    (late : j+(8*q+8*q^h) < q^12) (occupied : Occupied (bad k h) (j+(8*q+8*q^h))) :
    Uneven k 2 (8*q^h+1) (1-1/(q:ℝ)) (j+8*q) := by
  obtain ⟨n,nlo,nhi,loss⟩ := occupied
  let z := j+(8*q+8*q^h)
  have level : Nat.log 2 n=z := Nat.log_eq_of_pow_le_of_lt_pow nlo nhi
  obtain ⟨m,mlo,mhi,drop⟩ := loss
  rw [level] at mlo drop
  have sz : scale z ≤ q := eq ▸ scale_le (eq ▸ late)
  have gap := Nat.pow_le_pow_left sz h
  have lowerExp : j+8*q ≤ z-8*(scale z)^h := by dsimp only [z] at gap ⊢; omega
  have below : 2^(j+8*q) ≤ m := (Nat.pow_le_pow_right (by decide) lowerExp).trans mlo
  have above : n ≤ 2^(j+8*q+(8*q^h+1)) := by
    apply nhi.le.trans
    rw [show j+(8*q+8*q^h)+1=j+8*q+(8*q^h+1) by omega]
  have ps : 0 < (scale z:ℝ) := by dsimp [scale]; positivity
  have frac := one_div_le_one_div_of_le ps (by exact_mod_cast sz : (scale z:ℝ) ≤ q)
  have nonneg : 0 ≤ density k m := by unfold density; positivity
  exact ⟨m,mem_Icc.mpr ⟨below,mhi.trans above⟩,n,mem_Icc.mpr ⟨below.trans mhi,above⟩,
    drop.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left frac 1) nonneg)⟩

theorem stage_mass {k h a : ℕ} (hk : 3 ≤ k) (hpos : 1 ≤ h) (hsmall : h ≤ 6) (balance : h+a=10)
    (C : ℝ) (C₀ : 0 ≤ C) (growth : ∀ q : ℕ, 2 ≤ q → budget k 2 (2*q^12) ≤ C*(q:ℝ)^a) (t : ℕ) :
    mass (bad k h) (2^(4096^(t+1))) ≤ (16+100*C)*((2:ℝ)^(t+1))^11 := by
  let q := 2^(t+1)
  have qnat : 2 ≤ q := by dsimp [q]; rw [pow_succ]; have := Nat.two_pow_pos t; omega
  have q₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have q₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have qh : q ≤ q^h := by simpa using Nat.pow_le_pow_right (show 0 < q by omega) hpos
  let L := 8*q
  let H := 8*q^h+1
  let e := 8*q+8*q^h
  let w := L+L+H
  have qh₀ : 1 ≤ q^h := Nat.one_le_pow _ _ (by omega)
  have width : w ≤ 25*q^h := by dsimp [w,L,H]; omega
  have early : e ≤ 16*q^h := by dsimp [e]; omega
  have size : w ≤ q^12 := calc
    _ ≤ 25*q^h := width
    _ ≤ q^6*q^6 := Nat.mul_le_mul ((show 25 ≤ 2^6 by decide).trans (Nat.pow_le_pow_left qnat 6))
      (Nat.pow_le_pow_right (by omega) hsmall)
    _ = _ := (pow_add q 6 6).symm
  have loss := (budget_mono hk (by decide : 0 < 2) (show q^12+w ≤ 2*q^12 by omega)).trans (growth q qnat)
  have b := moving_mass (J:=q^12) (L:=L) (H:=H) (e:=e) hk
    (sub_nonneg.mpr ((div_le_one q₀).mpr q₁)) (by positivity : 0 ≤ 1/(4*(q:ℝ)))
    (margin qnat) (bad k h) (fun j hj occ => detect (t:=t) q rfl hj occ)
  change 1/(4*(q:ℝ))*mass (bad k h) (2^(q^12)) ≤ 1/(4*(q:ℝ))*e+(w:ℝ)*budget k 2 (q^12+w) at b
  have weight : (w:ℝ)*budget k 2 (q^12+w) ≤ (25*(q:ℝ)^h)*(C*(q:ℝ)^a) :=
    mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg w) |>.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast width) (by positivity))
  have product : (q:ℝ)^h*(q:ℝ)^a=(q:ℝ)^10 := by rw [←pow_add,balance]
  have factor : (25*(q:ℝ)^h)*(C*(q:ℝ)^a)=25*C*(q:ℝ)^10 := by rw [←product]; ring
  have earlyReal : (e:ℝ) ≤ 16*(q:ℝ)^11 := (by exact_mod_cast early : (e:ℝ) ≤ 16*(q:ℝ)^h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q₁ (by omega : h ≤ 11)) (by norm_num))
  rw [factor] at weight
  have b' : mass (bad k h) (2^(q^12)) ≤ e+4*(q:ℝ)*(25*C*(q:ℝ)^10) := by
    have m := b.trans (add_le_add (le_refl _) weight)
    field_simp at m
    nlinarith only [m]
  have res : mass (bad k h) (2^(q^12)) ≤ (16+100*C)*(q:ℝ)^11 := by
    nlinarith only [b',earlyReal]
  simpa only [q,stage_eq,Nat.cast_pow,Nat.cast_ofNat] using res

#print axioms stage_mass
end Erdos142MovingWindows
