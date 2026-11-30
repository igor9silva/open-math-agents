import MargemDoAgrupamentoAdaptativo

/-! A separate pair for each small step costs only a quadratic number
of columns. This absorbs even a cutoff of order (log p)². -/
namespace Erdos142Adaptive
open Erdos142PrimeRigidity
set_option maxHeartbeats 1800000

theorem guards_fit {p K m : ℕ} (pp : 0 < p) (big : 8192 ≤ bits p)
    (mk : m ≤ K) (height : K ≤ bits p) : (2*m*K+1)^2*K ≤ p := by
  have dyad (n : ℕ) (hn : 64 ≤ n) : 9*(n+1)^5 ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have grow : 9*(n+2)^5 ≤ 9*(n+1)^5*2 := by
        obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hn
        ring_nf
        omega
      rw [pow_succ];exact grow.trans (Nat.mul_le_mul_right 2 ih)
  have hi : 64 ≤ p.log2 := by dsimp only [bits] at big;omega
  have fifth : 9*(bits p)^5 ≤ p := (dyad p.log2 hi).trans (Nat.log2_self_le pp.ne')
  have prod:=Nat.mul_le_mul (mk.trans height) height
  have one : 1 ≤ (bits p)^2 := Nat.one_le_pow _ _ (Nat.zero_lt_succ _)
  have D : 2*m*K+1 ≤ 3*(bits p)^2 := by nlinarith only [prod,one]
  calc
    _ ≤ (3*(bits p)^2)^2*(bits p) := Nat.mul_le_mul (Nat.pow_le_pow_left D 2) height
    _ = 9*(bits p)^5 := by ring
    _ ≤ p := fifth

#print axioms guards_fit
end Erdos142Adaptive
