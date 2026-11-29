import ParametrosDeGradesCurtas
import ContagemTipicaTodos

/-! An all-length finite reduction to the density at a grid shorter by a
power of log n. The entropy can be paid at every large n by successive
ordinary grids and one digit product per level. -/
namespace Erdos142RepeatedGrids
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid Erdos142TwoRounds
  Erdos142ContainerFamilies Erdos142Counting Erdos142CountingTransfer Erdos142MovingWindows
open scoped Topology
set_option maxHeartbeats 2100000

noncomputable def costConstant (k : ℕ) : ℝ := 128*(k:ℝ)^2+1

theorem entropy_short {k n u : ℕ} (dom : Nat.log 2 n+1≤2^u)
    (cube : (Nat.log 2 n+1)^3≤r k n) :
    (((Nat.log 2 n-u+1:ℕ):ℝ)*stepBill k n u) ≤
      costConstant k*(r k n:ℝ)/(Nat.log 2 n+1:ℕ) := by
  let q : ℝ := (Nat.log 2 n+1:ℕ)
  let R : ℝ := r k n
  let c := 128*(k:ℝ)^2
  have qp : 0<q := by dsimp [q]; positivity
  have c₀ : 0≤c := by dsimp [c]; positivity
  have R₀ : 0≤R := Nat.cast_nonneg _
  have one : rate (8*u)*q^3 ≤ 1 := (mul_le_mul_of_nonneg_right
    (rate_antitone (show 3*u≤8*u by omega)) (by positivity : 0≤q^3)).trans (small_rate dom 3)
  have cub : q^3≤R := by dsimp [q,R]; exact_mod_cast cube
  have ln := log_interval (n:=n)
  have cnt : ((Nat.log 2 n-u+1:ℕ):ℝ) ≤ q := by
    dsimp [q]; exact_mod_cast (by omega : Nat.log 2 n-u+1≤Nat.log 2 n+1)
  let f := c*rate (8*u)*R+1
  have fp : 0≤f := by dsimp [f,c,rate,R]; positivity
  have raw : ((Nat.log 2 n-u+1:ℕ):ℝ)*stepBill k n u ≤ q*(f*q) := by
    apply mul_le_mul cnt (mul_le_mul_of_nonneg_left ln fp) (step_bill_nonneg ..) (by positivity)
  apply raw.trans
  change q*(f*q) ≤ (c+1)*R/q
  apply (le_div_iff₀ qp).mpr
  dsimp [f]
  nlinarith only [mul_le_mul_of_nonneg_left one (mul_nonneg c₀ R₀),cub]

theorem tiny_rate {j u : ℕ} (dom : j+1≤2^u) :
    (j:ℝ)*rate (16*u) ≤ 1/(j+1:ℕ) ∧ rate (16*u) ≤ 1/(j+1:ℕ) := by
  let q : ℝ := (j+1:ℕ)
  have qp : 0<q := by dsimp [q]; positivity
  have r₀ : 0≤rate (16*u) := by dsimp [rate]; positivity
  have tight : rate (16*u)*q^2 ≤ 1 := (mul_le_mul_of_nonneg_right
    (rate_antitone (show 2*u≤16*u by omega)) (sq_nonneg q)).trans (small_rate dom 2)
  have pay : q*rate (16*u) ≤ 1/q := (le_div_iff₀ qp).mpr (by linarith only [tight])
  have jle : (j:ℝ) ≤ q := by dsimp [q]; push_cast; linarith
  have one : 1 ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1≤j+1)
  have pad : rate (16*u) ≤ q*rate (16*u) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one r₀
  exact ⟨(mul_le_mul_of_nonneg_right jle r₀).trans pay,pad.trans pay⟩

theorem final_grid {k n u : ℕ} (hk : 3≤k) (hn : 0<n) (large : 128*k≤u)
    (space : 64*k*u≤Nat.log 2 n) (dom : Nat.log 2 n+1≤2^u) (shell : 2≤Nat.log 2 n+1)
    {B : Finset ℕ} (inside : B⊆Icc 1 n) (cheap : Cheap k (rate (16*u)) B) :
    (B.card:ℝ) ≤ (1+4/(Nat.log 2 n+1:ℕ))*((n:ℝ)*density k (width (Nat.log 2 n) k (16*u))) := by
  let j := Nat.log 2 n
  let q : ℝ := (j+1:ℕ)
  let z := 1/q
  let X := (n:ℝ)*density k (width j k (16*u))
  have qp : 0<q := by dsimp [q]; positivity
  have z₀ : 0≤z := by dsimp [z]; positivity
  have half : z≤1/2 := (div_le_div_iff₀ qp (by norm_num)).mpr (by
    simpa only [one_mul] using (show (2:ℝ)≤q by dsimp [q,j]; exact_mod_cast shell))
  obtain ⟨pair,pad⟩ := tiny_rate dom
  have enough : 8≤k*(16*u) := by nlinarith only [Nat.mul_le_mul hk (show 1≤u by omega)]
  have grid := rounded_grid (by omega : 1<k) hn enough (by simpa only [show 4*(k*(16*u))=64*k*u by ring] using space) inside cheap
  have X₀ : 0≤X := by dsimp [X,density]; positivity
  have controlled : (B.card:ℝ)*(1-z) ≤ (1+z)*X := (mul_le_mul_of_nonneg_left
    (sub_le_sub_left pair 1) (Nat.cast_nonneg (α:=ℝ) B.card)).trans
    (grid.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl pad) X₀))
  have factor : 1+z ≤ (1+4*z)*(1-z) := by
    nlinarith only [mul_nonneg z₀ (sub_nonneg.mpr half)]
  apply (mul_le_mul_iff_left₀ (by linarith : 0<1-z)).mp
  apply controlled.trans
  have h := mul_le_mul_of_nonneg_right factor X₀
  change (1+z)*X ≤ ((1+4/q)*X)*(1-z)
  exact h.trans_eq (by dsimp [z]; ring)

theorem cover_short {k n u : ℕ} (hk : 3≤k) (hn : 0<n) (large : 128*k≤u)
    (space : 64*k*u≤Nat.log 2 n) (dom : Nat.log 2 n+1≤2^u)
    (shell : 8*k^2≤Nat.log 2 n+1) (cube : (Nat.log 2 n+1)^3≤r k n) :
    let q : ℝ := (Nat.log 2 n+1:ℕ)
    Budget k n (costConstant k*(r k n:ℝ)/q)
      ((1+4/q)*((n:ℝ)*density k (width (Nat.log 2 n) k (16*u)))) := by
  let q : ℝ := (Nat.log 2 n+1:ℕ)
  have lb : 2≤Nat.log 2 n+1 := by nlinarith only [shell,hk,sq_nonneg (k-1:ℤ)]
  have small : rate (16*u) ≤ 1/(8*(k:ℝ)^2) := (tiny_rate dom).2.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<8*(k:ℝ)^2) (by exact_mod_cast shell))
  have err : (Nat.log 2 n:ℝ)*rate (16*u) ≤ 1/2 := (tiny_rate dom).1.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast lb))
  exact enlarge (iterate hk hn large small err u le_rfl space
    (fun _ inside cheap => final_grid hk hn large space dom lb inside cheap)) (entropy_short dom cube) le_rfl

noncomputable def gridLength (k n : ℕ) := width (Nat.log 2 n) k (16*terminal k (Nat.log 2 n))

theorem at_every_length {k : ℕ} (hk : 3≤k) :
    ∀ᶠ n : ℕ in atTop, Budget k n (costConstant k*(r k n:ℝ)/(Nat.log 2 n+1:ℕ))
      ((1+4/(Nat.log 2 n+1:ℕ))*((n:ℝ)*density k (gridLength k n))) := by
  have lim := level_atTop (by decide : 1<2)
  filter_upwards [eventually_ge_atTop 1,lim.eventually_ge_atTop (8*k^2),(lim (terminal_room k)),
    poly_le_extremal hk] with n pos big room cube
  exact cover_short hk pos (by unfold terminal; omega) room (terminal_power ..) (by omega) cube

#print axioms cover_short
#print axioms at_every_length
end Erdos142RepeatedGrids
