import EscalaDeDoisTercos
import TransferenciaDasJanelasDiagonais
import LimiarDeMaranNoPlato

/-! An explicit unconditional two-thirds-power lower bound for the first
increase of the prime-grid extremum. The sole analytic input on primes
is an effective Chebyshev bound on the ordinary primorial. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142Newton Erdos142Diagonal Erdos142MissingSites Erdos142Seven
open Erdos142MixedPlateau Erdos142FirstHorizon Erdos142PrimePlateau
set_option maxHeartbeats 2600000

theorem two_thirds_plateau {p j : ℕ} (prime : p.Prime) (hj : 1 ≤ j)
    (large : 2^192 ≤ p) (scale : (256*j)^3 ≤ p^2) :
    r p (p*(p-1)+j)=(p-1)^2 := by
  obtain ⟨x,xpos,low,p3,p4,degree_,logs,big⟩ := cube_parameters large
  have unit : 0 < x^4 := pow_pos xpos _
  have jle : j ≤ j*x^4 := Nat.le_mul_of_pos_right _ unit
  have work := Nat.mul_le_mul scale low
  have cap : 256*(j*x^4) ≤ p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    calc
      (256*(j*x^4))^3 = (256*j)^3*x^12 := by ring
      _ ≤ p^2*p := work
      _ = p^3 := by ring
  have jq : 4*j ≤ p := by omega
  let T := 97*x^4
  have cost : j*T+27*bits p*(j-1) ≤ 98*(j*x^4) := by
    have cheap := Nat.mul_le_mul logs (Nat.sub_le j 1)
    rw [Nat.mul_comm (x^4) j] at cheap
    have eq : j*T=97*(j*x^4) := by dsimp only [T];ring
    omega
  apply plateau_of_no_transversal prime
  intro H fit hit budget
  have result := affine_block_transfer (j:=j) (T:=T) (by omega : 8 ≤ p) jq
    (by dsimp only [T];omega) (by dsimp only [T];omega) fit hit budget
  have rigid (u : ℕ) (col : ℕ → ℕ) (ub : u+T ≤ p-1) (run : SingletonRun p u T H col)
      (i : ℕ) (hi : i < T) : (col i:ℤ)=col 0+(i:ℤ)*((col 1:ℤ)-col 0) := by
    have room := (Nat.mul_le_mul_right p ub).trans (Nat.le_add_right ((p-1)*p) j)
    exact affine_by_two_tests prime.pos room hit run (cube_tests prime.pos xpos p3 p4 degree_ logs big) hi
  have small := result rigid
  omega

theorem two_thirds_wait {p j : ℕ} (prime : p.Prime) (hj : 1 ≤ j)
    (large : 2^192 ≤ p) (scale : (256*j)^3 ≤ p^2) :
    j < firstFailure p - p*(p-1) := by
  have eq := two_thirds_plateau prime hj large scale
  have start_ : start p ≤ p*(p-1)+j := by dsimp [start];rw [mul_comm (p-1) p];omega
  have test := plateau_anywhere prime (by omega) start_
  omega

#print axioms two_thirds_plateau
#print axioms two_thirds_wait
end Erdos142PrimeRigidity
