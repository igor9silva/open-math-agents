import CustoDaJanelaDiagonal
import ContasParaRaizQuadrada

/-! An explicit length bound for each sufficiently large diagonal window,
in terms of its own row surplus, as proposed by 555tery in research log 7. -/
namespace Erdos142Diagonal
open Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2200000

theorem log_by_bits (n : ℕ) : Real.log ((n:ℝ)+1) ≤ (bits n:ℝ)*Real.log 2 := by
  have small : n+1 ≤ 2^(bits n) := Nat.lt_log2_self
  have cast_ : (n:ℝ)+1 ≤ (2:ℝ)^(bits n) := by exact_mod_cast small
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) cast_

theorem half_theta {B : ℕ} (big : 2^40 ≤ B) : (B:ℝ)/2*Real.log 2 ≤ Chebyshev.theta B := by
  let s := Real.sqrt B
  let L : ℝ := bits B
  have bit := bits_square_small big
  have le : bits B ≤ (bits B)^2 := by rw [pow_two];apply Nat.le_mul_self
  have scale : 128*bits B ≤ B.sqrt := (Nat.mul_le_mul_left _ le).trans bit
  have realScale : 128*L ≤ s :=
    (show (128:ℝ)*(bits B:ℝ) ≤ B.sqrt by exact_mod_cast scale).trans Real.nat_sqrt_le_real_sqrt
  have L0 : 0 ≤ L := Nat.cast_nonneg _
  have L1 : (1:ℝ) ≤ L := by change (1:ℝ) ≤ (bits B:ℝ);exact_mod_cast (Nat.le_add_left 1 B.log2)
  have s1 : 1 ≤ s := by linarith only [realScale,L1]
  have sq : s^2=(B:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have cost : (1+2*s)*L ≤ (B:ℝ)/2 := by
    nlinarith only [sq,mul_le_mul_of_nonneg_right realScale (show 0 ≤ s by linarith),mul_nonneg L0 (sub_nonneg.mpr s1)]
  have b0 : (0:ℝ)<B := by exact_mod_cast (show 0 < B by omega)
  have log1 := log_by_bits B
  have lnB := (Real.log_le_log b0 (show (B:ℝ)≤B+1 by linarith)).trans log1
  have err := mul_le_mul_of_nonneg_left lnB (show (0:ℝ)≤2*s by linarith)
  have scaled := mul_le_mul_of_nonneg_right cost (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  change _ ≤ L*_ at log1
  change _ ≤ 2*s*(L*_) at err
  apply le_trans _ (Chebyshev.theta_ge B)
  change _ ≤ _ - _ - 2*s*_
  nlinarith only [log1,err,scaled]

theorem length_by_cost {p b B k : ℕ} (bp : 0 < b) (bsmall : b ≤ p)
    (big : 2^40 ≤ B) (small : B ≤ p)
    (geom : Chebyshev.theta B ≤ Real.log b+(k:ℝ)*Real.log ((B:ℝ)*p)) :
    B ≤ (2+4*k)*bits p := by
  let L : ℝ := bits p
  have B0 : 0 < B := by omega
  have bb : (0:ℝ)<b := by exact_mod_cast bp
  have rb : (0:ℝ)<B := by exact_mod_cast B0
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0 < p by omega)
  have near : (B:ℝ)≤(p:ℝ)+1 := by exact_mod_cast (show B ≤ p+1 by omega)
  have lb : Real.log b ≤ L*Real.log 2 :=
    (Real.log_le_log bb (by exact_mod_cast (show b ≤ p+1 by omega))).trans (log_by_bits p)
  have ls := (Real.log_le_log rb near).trans (log_by_bits p)
  have lp := (Real.log_le_log pp (show (p:ℝ) ≤ p+1 by linarith)).trans (log_by_bits p)
  have prod : Real.log ((B:ℝ)*p) ≤ 2*L*Real.log 2 := by rw [Real.log_mul rb.ne' pp.ne'];dsimp [L];linarith
  have lower := (half_theta big).trans geom
  have update := mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg k)
  have both : (B:ℝ)*Real.log 2 ≤ ((2+4*(k:ℝ))*L)*Real.log 2 := by nlinarith only [lower,lb,update]
  have final_ := le_of_mul_le_mul_right both (Real.log_pos (by norm_num))
  dsimp only [L] at final_
  exact_mod_cast final_

theorem diagonal_length {p N x q b B : ℕ} {H : Finset ℕ} (length_ : q+b=p)
    (bp : 0 < b) (big : 2^40 ≤ B) (small : B ≤ p) (left_ : q*B < x) (right_ : x+B*b ≤ N)
    (kept : x∉H) (hit : hits p N H) (holes : ∀ k∈Finset.Icc 1 B,x+k*b∈H) :
    B ≤ (6+4*rowSurplus p (row p (x-q*B)) (B+1) H)*bits p := by
  have geom := theta_cost length_ bp (by omega) left_ right_ kept hit
  have size := length_by_cost bp (by omega : b ≤ p) big small geom
  have num := diagonal_surplus length_ bp left_ holes
  exact size.trans (Nat.mul_le_mul_right _ (by omega))

#print axioms diagonal_length
end Erdos142Diagonal
