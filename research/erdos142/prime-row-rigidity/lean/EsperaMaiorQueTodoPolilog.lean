import PlatoPorDivisaoBalanceada

namespace Erdos142PrimeRigidity
open Filter Erdos142FirstHorizon
set_option maxHeartbeats 1900000

/-- Directly evaluable lower bound for the length of the prime plateau. -/
theorem effective_prime_wait {p : ℕ} (prime : p.Prime) (hp : 3 ≤ p)
    (large : 2*(10+bits (bits p)) ≤ p.log2) :
    2^(p.log2/(2*(10+bits (bits p)))-1) < firstFailure p-p*(p-1) := by
  let d := 2*(10+bits (bits p))
  have dp : 0 < d := by dsimp [d];omega
  have q1 : 1 ≤ p.log2/d := (Nat.le_div_iff_mul_le dp).mpr (by simpa only [one_mul] using large)
  apply prime_wait_power prime hp
  calc
    2*(p.log2/d-1+1)*(10+bits (bits p)) = (p.log2/d)*d := by rw [Nat.sub_add_cancel q1];dsimp only [d];ring
    _ ≤ _ := Nat.div_mul_le_self ..

private theorem cube_le_power {s : ℕ} (hs : 16 ≤ s) : (s+1)^3 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
      rw [pow_succ 2 s]
      have sq := Nat.mul_le_mul_right s hs
      have cub := Nat.mul_le_mul_right (s*s) hs
      nlinarith only [sq,cub,ih,hs]

/-- For every fixed degree, all sufficiently large primes have a first
incompatible offset larger than that power of their integer logarithm. -/
theorem superpolylog_wait (k : ℕ) : ∀ᶠ p in (atTop ⊓ 𝓟 {p : ℕ | p.Prime}),
    p.log2^k < firstFailure p-p*(p-1) := by
  apply eventually_inf_principal.mpr
  let M := 16+8*(k+1)
  refine eventually_atTop.mpr ⟨2^(2^M),fun p large prime => ?_⟩
  let s := (bits p).log2
  have pos : 0 < bits p := by dsimp [bits];omega
  have upper : 2^M ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr large
  have sm : M ≤ s := (Nat.le_log2 pos.ne').mpr (upper.trans (by dsimp [bits];omega))
  have pw := (cube_le_power (show 16 ≤ s by dsimp [M] at sm;omega)).trans (Nat.log2_self_le pos.ne')
  change (s+1)^3 ≤ p.log2+1 at pw
  have h : 2*(k*(s+1)+1)*(10+(s+1))+1 ≤ (s+1)^3 := by
    have a : k*(s+1)+1 ≤ (k+1)*(s+1) := by rw [Nat.succ_mul];omega
    have b : 10+(s+1) ≤ 2*(s+1) := by dsimp [M] at sm;omega
    have prod := Nat.mul_le_mul a b
    have factor := Nat.mul_le_mul_right ((s+1)^2) (show 4*(k+1)+1 ≤ s+1 by dsimp [M] at sm;omega)
    nlinarith only [prod,factor,Nat.zero_le (s*s),Nat.zero_le s]
  have room : 2*(k*(s+1)+1)*(10+bits (bits p)) ≤ p.log2 := by change 2*(k*(s+1)+1)*(10+(s+1)) ≤ p.log2;omega
  have pp : 3 ≤ p := by have := Nat.log2_le_self p;have := Nat.lt_two_pow_self (n:=M);dsimp only [M] at *;omega
  have wait := prime_wait_power prime pp room
  have lim : bits p < 2^(s+1) := (Nat.log2_lt pos.ne').mp (by dsimp [s];omega)
  have raw : p.log2 ≤ 2^(s+1) := by dsimp only [bits] at lim;omega
  have comp := Nat.pow_le_pow_left raw k
  rw [←pow_mul,Nat.mul_comm (s+1) k] at comp
  exact comp.trans_lt wait

#print axioms effective_prime_wait
#print axioms superpolylog_wait
end Erdos142PrimeRigidity
