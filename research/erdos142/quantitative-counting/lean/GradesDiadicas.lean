import ContagemTipicaVerificada

/-! A dyadic form of Pollard's prime-grid inequality for two successive
applications of the Campos--Samotij container theorem. -/
namespace Erdos142DyadicGrid
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142PollardGrid Erdos142CountingTransfer
open scoped Nat.Prime Topology
set_option maxHeartbeats 1900000

noncomputable def rate (h : ℕ) : ℝ := 1/(2:ℝ)^h
def maxStep (k h : ℕ) : ℕ := 2^(2*(k*h))
def width (j k h : ℕ) : ℕ := 2^(j-4*(k*h))

theorem log_two_bounds : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have a := one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
  have b := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  norm_num at a b ⊢
  constructor <;> linarith

private theorem twice_exp {t : ℕ} (ht : 8 ≤ t) : 8*t+8 ≤ 2^t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 8+(a+1)=(8+a)+1 by omega,pow_succ]
    omega

theorem primes_at_square {t : ℕ} (ht : 8 ≤ t) :
    (2:ℝ)^t ≤ (((2^(2*t):ℕ).primesLE.card:ℕ):ℝ) := by
  let x := (2:ℝ)^t
  have xp : 0 < x := by dsimp [x]; positivity
  have tp : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have size : 8*(t:ℝ)+8 ≤ x := by dsimp [x]; exact_mod_cast twice_exp ht
  have one : 1 < x^2 := by nlinarith only [sq_nonneg (x-1),size,tp]
  have id : (((2^(2*t):ℕ):ℝ))=x^2 := by push_cast; dsimp [x]; rw [←pow_mul,Nat.mul_comm]
  have logx : log (x^2)=2*((t:ℝ)*log 2) := by simp [x,log_pow]
  have cap : log (x^2) ≤ 2*t := by
    rw [logx]; nlinarith only [mul_le_mul_of_nonneg_left log_two_bounds.2 tp]
  have padded : log (x^2+2) ≤ 2*t+1 := by
    have le := log_le_log (by positivity : 0 < x^2+2)
      (by nlinarith only [size,tp,sq_nonneg (x-1)] : x^2+2 ≤ 2*x^2)
    rw [log_mul (by norm_num) (by positivity)] at le
    linarith only [le,cap,log_two_bounds.2]
  have cheb := Chebyshev.pi_ge' one
  rw [←id,Nat.floor_natCast] at cheb
  rw [Nat.primesLE_card_eq_primeCounting]
  apply le_trans _ cheb
  rw [id]
  apply (le_div_iff₀ (log_pos one)).mpr
  have grow := mul_le_mul_of_nonneg_right size xp.le
  have left := mul_le_mul_of_nonneg_left cap xp.le
  have right := mul_le_mul_of_nonneg_left log_two_bounds.1 (sub_nonneg.mpr one.le)
  nlinarith only [grow,left,right,padded,size,tp,xp.le]

private theorem weighted_steps {k h : ℕ} (hk : 0 < k) (large : 8 ≤ k*h) :
    (2:ℝ)^h ≤ ((maxStep k h).primesLE.card:ℝ)*(rate h)^(k-1) := by
  have cnt := primes_at_square large
  have split : k*h=h*(k-1)+h := by
    calc
      k*h = (k-1+1)*h := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = _ := by ring
  have eq : (2:ℝ)^(k*h)*(rate h)^(k-1)=(2:ℝ)^h := by
    rw [split,pow_add,pow_mul,rate,one_div_pow]
    field_simp
  rw [←eq]
  exact mul_le_mul_of_nonneg_right cnt (by dsimp [rate]; positivity)

theorem rounded_grid {k n h : ℕ} (hk : 1 < k) (hn : 0 < n) (large : 8 ≤ k*h)
    (room : 4*(k*h) ≤ Nat.log 2 n) {B : Finset ℕ} (inside : B ⊆ Icc 1 n)
    (cheap : Cheap k (rate h) B) :
    (B.card:ℝ)*(1-(Nat.log 2 n:ℝ)*rate h) ≤
      (1+rate h)*((n:ℝ)*density k (width (Nat.log 2 n) k h)) := by
  let j := Nat.log 2 n
  let D := maxStep k h
  let m := width j k h
  let P := D.primesLE
  have posP : P.Nonempty := card_pos.mp (by
    have pos := (pow_pos (by norm_num : (0:ℝ)<2) (k*h)).trans_le (primes_at_square large)
    exact_mod_cast pos)
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have mp : 0 < (m:ℝ) := by dsimp [m,width]; positivity
  have dp : 0 < (D:ℝ) := by dsimp [D,maxStep]; positivity
  have qp : 0 < rate h := by dsimp [rate]; positivity
  have qu : rate h ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have grid := grid_estimate hk hn P posP (fun _ a => Nat.prime_of_mem_primesLE a)
    (fun _ a => Nat.le_of_mem_primesLE a) B inside qp qu cheap (m:=m) (D:=D)
  let z := (n:ℝ)+(D:ℝ)*m
  let e := (j:ℝ)/((P.card:ℝ)*(rate h)^(k-1))
  let a := (D:ℝ)*m/(n:ℝ)
  let X := (n:ℝ)*density k m
  have zp : 0 < z := by dsimp [z]; positivity
  change (m:ℝ)/z*B.card*(1-e) ≤ r k m at grid
  have cross : (m:ℝ)*B.card*(1-e) ≤ (r k m:ℝ)*z := (div_le_iff₀ zp).mp
    (show (m:ℝ)*B.card*(1-e)/z ≤ r k m from (le_of_eq (by ring)).trans grid)
  have raw : (B.card:ℝ)*(1-e) ≤ (1+a)*X := calc
    _ = (m:ℝ)*B.card*(1-e)/m := by field_simp
    _ ≤ ((r k m:ℝ)*z)/m := div_le_div_of_nonneg_right cross mp.le
    _ = _ := by dsimp [X,a,z,density]; field_simp
  have pc : e ≤ (j:ℝ)*rate h := by
    dsimp [e,rate]
    rw [←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (weighted_steps (by omega) large)
  have hkg : h ≤ k*h := by simpa using Nat.mul_le_mul_right h (show 1 ≤ k by omega)
  have ns : D*m*2^h ≤ n := by
    dsimp [D,m,maxStep,width]
    rw [←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [j]; omega)).trans
      (Nat.pow_log_le_self 2 hn.ne')
  have pad : a ≤ rate h := by
    dsimp [a,rate]
    apply (div_le_div_iff₀ nn (by positivity)).mpr
    simpa only [one_mul] using (show (D:ℝ)*m*(2:ℝ)^h ≤ n by exact_mod_cast ns)
  have X₀ : 0 ≤ X := by dsimp [X,density]; positivity
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left pc 1) (Nat.cast_nonneg _)).trans
    (raw.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl pad) X₀))

#print axioms primes_at_square
#print axioms rounded_grid
end Erdos142DyadicGrid
