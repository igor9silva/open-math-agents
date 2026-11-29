import ProdutoDoisEstagios

/-! At a good Behrend window, a second prime-grid step gives containers
of at most (1+8/Q) times the exact extremal size. -/
namespace Erdos142TwoRounds
open Finset Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid Erdos142CountingTransfer
open Erdos142MovingWindows
set_option maxHeartbeats 1600000

theorem fine_size {k n : ℕ} (hk : 3 ≤ k) (hn : 0<n)
    (j q : ℕ) (shell : j=Nat.log 2 n) (phase : q=scale j) (q₄ : 4≤q)
    (good : ¬ bad k 4 n) (room : 4*(k*innerIndex k q)≤j)
    (window : 4*(k*innerIndex k q)≤8*q^4) (enough : 8≤k*innerIndex k q)
    (err : (j:ℝ)*rate (innerIndex k q) ≤ 1/(q:ℝ))
    (pad : rate (innerIndex k q) ≤ 1/(q:ℝ))
    {B : Finset ℕ} (inside : B⊆Icc 1 n) (cheap : Cheap k (rate (innerIndex k q)) B) :
    (B.card:ℝ) ≤ (1+8/(q:ℝ))*(r k n:ℝ) := by
  subst j
  let j := Nat.log 2 n
  let h := innerIndex k q
  let m := width j k h
  let z : ℝ := 1/(q:ℝ)
  let X := (n:ℝ)*density k m
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have z₀ : 0 ≤ z := by dsimp [z]; positivity
  have small : z ≤ 1/4 := (div_le_div_iff₀ qp (by norm_num : (0:ℝ)<4)).mpr
    (by simpa using (show (4:ℝ) ≤ q by exact_mod_cast q₄))
  have zp : 0 < 1-z := by linarith
  have X₀ : 0 ≤ X := by dsimp [X,density]; positivity
  have lower : 2^(j-8*q^4) ≤ m := by
    apply Nat.pow_le_pow_right (by decide : 0<2)
    apply Nat.sub_le_sub_left window
  have upper : m ≤ n := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le j _)).trans
    (Nat.pow_log_le_self 2 hn.ne')
  have criterion : (1-z)*density k m ≤ density k n := by
    apply le_of_lt
    apply lt_of_not_ge
    intro fail
    apply good
    refine ⟨m,?_,upper,?_⟩
    · simpa only [←phase] using lower
    · simpa only [←phase,z] using fail
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have smooth : (1-z)*X ≤ r k n := calc
    _ = ((1-z)*density k m)*(n:ℝ) := by dsimp [X]; ring
    _ ≤ density k n*(n:ℝ) := mul_le_mul_of_nonneg_right criterion nn.le
    _ = _ := div_mul_cancel₀ _ nn.ne'
  have raw := rounded_grid (by omega : 1<k) hn enough room inside cheap
  change (B.card:ℝ)*(1-(j:ℝ)*rate h) ≤ (1+rate h)*X at raw
  have grid : (B.card:ℝ)*(1-z) ≤ (1+z)*X :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left err 1) (Nat.cast_nonneg _)).trans
      (raw.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl pad) X₀))
  have hit : (B.card:ℝ)*(1-z)^2 ≤ (1+z)*(r k n) := calc
    _ = ((B.card:ℝ)*(1-z))*(1-z) := by ring
    _ ≤ ((1+z)*X)*(1-z) := mul_le_mul_of_nonneg_right grid zp.le
    _ = (1+z)*((1-z)*X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left smooth (by positivity)
  have sq : 1-2*z ≤ (1-z)^2 := by nlinarith only [sq_nonneg z]
  have factor : 1+z ≤ (1+8*z)*(1-z)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left sq (by positivity : 0≤1+8*z),
      mul_nonneg z₀ (sub_nonneg.mpr small),z₀]
  have last : (B.card:ℝ) ≤ (1+8*z)*(r k n) := (mul_le_mul_iff_left₀ (sq_pos_of_pos zp)).mp (calc
    _ ≤ _ := hit
    _ ≤ ((1+8*z)*(1-z)^2)*(r k n) := mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg _)
    _ = _ := by ring)
  convert last using 1 <;> dsimp [z] <;> ring

#print axioms fine_size
end Erdos142TwoRounds
