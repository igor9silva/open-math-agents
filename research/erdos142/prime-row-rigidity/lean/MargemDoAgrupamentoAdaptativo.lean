import RotulosDosPassos
import ContasParaRaizQuadrada

/-! The divisibility stretch is small enough for the fourth-power
allowance in the incidence estimate, even with R as large as the bit
length of p. -/
namespace Erdos142Adaptive
open Erdos142PrimeRigidity
set_option maxHeartbeats 1700000

theorem stretch_allowance {p R : ℕ} (pp : 0 < p) (big : 8192 ≤ bits p)
    (rp : 1 ≤ R) (scale : R ≤ bits p) :
    4*stretchBound (bits p)+1 ≤ p ∧
    16*R*(3+256*R*(stretchBound (bits p))^4) ≤ p := by
  let L:=bits p
  let Q:=stretchBound L
  have exp : 12+16*(L/64) ≤ p.log2 := by
    change 8192 ≤ p.log2+1 at big
    change 12+16*((p.log2+1)/64) ≤ p.log2
    omega
  have dyad : (64*Q^4)^2 = 2^(12+16*(L/64)) := by
    calc
      _ = ((2:ℕ)^6*(2^(2*(L/64)))^4)^2 := rfl
      _ = 2^((6+(2*(L/64))*4)*2) := by rw [pow_mul 2 (6+(2*(L/64))*4) 2, pow_add 2 6, pow_mul 2 (2*(L/64)) 4]
      _ = _ := by congr 1;ring
  have root : 64*Q^4 ≤ p.sqrt :=
    Nat.le_sqrt'.mpr (dyad.le.trans ((Nat.pow_le_pow_right (by decide) exp).trans (Nat.log2_self_le pp.ne')))
  have high : 40 ≤ p.log2 := by change 8192 ≤ p.log2+1 at big;omega
  have square := bits_square_small ((Nat.le_log2 pp.ne').mp high)
  have budget : 8192*L^2*Q^4 ≤ p := calc
    _ = (128*L^2)*(64*Q^4) := by ring
    _ ≤ p.sqrt*p.sqrt := Nat.mul_le_mul square root
    _ ≤ p := Nat.sqrt_le p
  have Q1 : 1 ≤ Q := Nat.one_le_two_pow
  have pow1 : 1 ≤ Q^4 := Nat.one_le_pow _ _ Q1
  have q4 : Q ≤ Q^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right Q1 (show 1 ≤ 4 by decide)
  have atLeast := Nat.mul_le_mul rp pow1
  have sum : 3+256*R*Q^4 ≤ 512*R*Q^4 := by nlinarith only [atLeast]
  have room := root.trans (Nat.sqrt_le_self p)
  constructor
  · change 4*Q+1 ≤ p;omega
  · calc
      _ ≤ 16*R*(512*R*Q^4) := Nat.mul_le_mul_left _ sum
      _ = 8192*R^2*Q^4 := by ring
      _ ≤ 8192*L^2*Q^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 2))
      _ ≤ p := budget

#print axioms stretch_allowance
end Erdos142Adaptive
