import PlatoEmDuasEscalas
import ContasParaRaizQuadrada

/-! A square-root lower bound, without a logarithmic loss, on the first
growth above the prime-grid extremum. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau Erdos142FirstHorizon Erdos142PrimePlateau
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem square_root_plateau_large {p j : ℕ} (prime : p.Prime) (hj : 1 ≤ j)
    (large : 2^40 ≤ p) (scale : 128*j ≤ p.sqrt) :
    r p (p*(p-1)+j)=(p-1)^2 := by
  let u := p.sqrt
  let L := bits p
  let A := 16*(u+1)
  let m := (j-1)/L+1
  have l1 : 1 ≤ L := Nat.le_add_left 1 _
  have logCost : 128*L^2 ≤ u := bits_square_small large
  have lsq : L ≤ L^2 := by simpa [pow_two] using Nat.le_mul_self L
  have ll : 128*L ≤ u := (Nat.mul_le_mul_left 128 lsq).trans logCost
  change 128*j ≤ u at scale
  have square : u^2 ≤ p := Nat.sqrt_le' p
  have jp : j ≤ p := by have le := Nat.sqrt_le_self p;change u ≤ p at le;omega
  have ms : j ≤ m*L ∧ m*L ≤ j+L := by
    have div := Nat.mod_add_div (j-1) L
    have rem := Nat.mod_lt (j-1) l1
    change j ≤ ((j-1)/L+1)*L ∧ ((j-1)/L+1)*L ≤ j+L
    rw [Nat.succ_mul,Nat.mul_comm ((j-1)/L) L];omega
  have bound : m*(L*A) ≤ p-1 := by
    have a : A ≤ 32*u := by dsimp [A];omega
    have small : 64*(m*L) ≤ u := by omega
    have work := Nat.mul_le_mul small a
    have non := Nat.mul_pos (show 0 < u by omega) (show 0 < u by omega)
    rw [pow_two] at square
    nlinarith only [work,square,non,show p-1+1=p by have := prime.pos;omega]
  have big : 8*(p.sqrt+j+2) ≤ A := by change 8*(u+j+2) ≤ 16*(u+1);omega
  have pay : L+(2*L+1)*L < A := by dsimp only [A];nlinarith only [logCost,lsq,l1]
  have high : L+(2*L+1)*j < L*A := by
    have jL := Nat.mul_le_mul_right j l1
    have lu := Nat.mul_le_mul_left L (show j ≤ u by omega)
    dsimp only [A];nlinarith only [jL,lu,l1]
  exact two_scale_plateau prime hj jp ms.1 bound big pay high

theorem square_root_plateau {p j : ℕ} (prime : p.Prime) (hj : 1 ≤ j)
    (large : 65536*j^2 < p) : r p (p*(p-1)+j)=(p-1)^2 := by
  by_cases high : 2^40 ≤ p
  · apply square_root_plateau_large prime hj high
    apply Nat.le_sqrt'.mpr
    nlinarith only [large,Nat.zero_le (j^2)]
  · have small : bits p ≤ 40 := by
      have low := (Nat.log2_lt (by have := prime.pos;omega : p≠0)).mpr (show p < 2^40 by omega)
      dsimp only [bits];omega
    have j2 := Nat.le_mul_self j
    have jp : j ≤ p := by rw [pow_two] at large;omega
    apply square_log_plateau prime hj jp
    have cost := Nat.mul_le_mul_left (1024*j^2) small
    nlinarith only [cost,large,Nat.zero_le (j^2)]

theorem square_root_wait {p : ℕ} (prime : p.Prime) (large : 2^40 ≤ p) :
    p.sqrt/128 < firstFailure p-p*(p-1) := by
  let j := p.sqrt/128
  have lo : 128 ≤ p.sqrt := Nat.le_sqrt'.mpr (by omega)
  have j1 : 1 ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr (by simpa using lo)
  have room : 128*j ≤ p.sqrt := (Nat.mul_div_le p.sqrt 128)
  have eq := square_root_plateau_large prime j1 large room
  have start_ : start p ≤ p*(p-1)+j := by dsimp [start];rw [mul_comm (p-1) p];omega
  have test := plateau_anywhere prime (by omega) start_
  change j < firstFailure p-p*(p-1)
  omega

#print axioms square_root_plateau
#print axioms square_root_wait
end Erdos142PrimeRigidity
