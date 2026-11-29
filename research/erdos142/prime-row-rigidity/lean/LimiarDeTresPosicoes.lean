import TresFaixasDeMaran
import RigidezDoPlatoPrimo

/-! For the published conjecture itself, retaining the middle-band case
separately saves a full logarithmic loss in the finite threshold. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2000000

private theorem large_log_conditions (k : ℕ) (hk : 43 ≤ k) :
    (32*(k+1))^2 ≤ 2^k ∧ 1365^2*(k+1)^4 < 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have inc : 8*(k+2) ≤ 9*(k+1) := by omega
    have twice (n : ℕ) (pos : 0 < n) {a b : ℕ} (h : n*a ≤ n*b) : a ≤ b := Nat.le_of_mul_le_mul_left h pos
    have sq : (k+2)^2 ≤ 2*(k+1)^2 := by
      apply twice 64 (by decide)
      have z := Nat.pow_le_pow_left inc 2
      nlinarith only [z,Nat.zero_le ((k+1)^2)]
    have fourth : (k+2)^4 ≤ 2*(k+1)^4 := by
      apply twice 4096 (by decide)
      have z := Nat.pow_le_pow_left inc 4
      nlinarith only [z,Nat.zero_le ((k+1)^4)]
    rw [pow_succ 2 k]
    constructor
    · calc (32*(k+1+1))^2 = 32^2*(k+2)^2 := mul_pow ..
           _ ≤ 32^2*(2*(k+1)^2) := Nat.mul_le_mul_left _ sq
           _ = (32*(k+1))^2*2 := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ ih.1
    · calc 1365^2*(k+1+1)^4 ≤ 1365^2*(2*(k+1)^4) := Nat.mul_le_mul_left _ fourth
           _ = (1365^2*(k+1)^4)*2 := by ring
           _ < _ := Nat.mul_lt_mul_of_pos_right ih.2 (by decide)

theorem maran_43_bits {p : ℕ} (prime : p.Prime) (large : 2^43 ≤ p) :
    w₂ p (p+2)=p*(p-1)+3 := by
  let u := p.sqrt
  let L := bits p
  let t := u+1
  let Q := 8*(t+4)
  let T := logFee p
  let R := p-1
  let N := R*p+3
  have exponent : 43 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr large
  have lp : 44 ≤ L := by dsimp [L,bits];omega
  have pp : 3 ≤ p := by have := Nat.log2_le_self p;omega
  have numeric := large_log_conditions p.log2 exponent
  have logSq : (32*L)^2 ≤ p := numeric.1.trans (Nat.log2_self_le prime.ne_zero)
  have base : 32*L ≤ u := Nat.le_sqrt'.mpr logSq
  have cutoff : 1365^2*L^4 < p := numeric.2.trans_le (Nat.log2_self_le prime.ne_zero)
  have tmax : T ≤ 17*L := by change 8*(2*L+2) ≤ 17*L;omega
  have qmax : Q ≤ 9*u := by dsimp only [Q,t];omega
  have long : 24+8*T < Q := by dsimp only [Q,t];omega
  apply (fixed_offset prime pp 2).mpr
  change r p (p*(p-1)+3)=(p-1)^2
  apply plateau_of_no_transversal prime
  intro H fit hit cheap
  have room : R*p ≤ N := by dsimp [N];omega
  have budget : H.card ≤ R+2 := by dsimp [R];omega
  have root : p ≤ t*t := (Nat.lt_succ_sqrt p).le
  have fee : BandFee p N R T := lcm_band_fee prime (by dsimp [R];omega) room
  obtain ⟨c,c1,cp,near⟩ := three_band_deficit prime (show R=p-1 from rfl) (by dsimp [R];omega) room hit budget root fee long
  change (missing p H c 0 R).card ≤ 5*Q+30+2*(Q+5)*T at near
  obtain ⟨x,hx,same,keep⟩ := retained_in_column prime.two_le pp c1 cp hit cheap
  have awayN := away_from_column prime.pos c1 cp budget same
  have np : N ≤ 2*p^2 := by
    have r := Nat.mul_le_mul_right p (Nat.sub_le p 1)
    dsimp only [N,R];nlinarith only [r,pp,Nat.le_mul_self p]
  have pay := lcm_off_column prime (by simpa only [mul_comm p (p-1)] using room) np (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 fit hit keep
  let M := (away p x H).card
  change p-1 ≤ (3*L+1)*M at pay
  have mass : M ≤ 341*u*L := by
    have product := Nat.mul_le_mul (show Q+5 ≤ 10*u by omega) tmax
    have small : 5*Q+32 ≤ 44*u := by dsimp only [Q,t];omega
    have lbig : 44*u ≤ u*L := by simpa only [mul_comm u L] using Nat.mul_le_mul_right u lp
    change (away p x H).card ≤ 341*u*L
    nlinarith only [near,awayN,product,small,lbig]
  have smallA := Nat.mul_le_mul (show 3*L+1 ≤ 4*L by omega) mass
  have one : 1 ≤ u*L^2 := Nat.mul_pos (by omega) (by positivity)
  have decr : p-1+1=p := by omega
  have bound : p ≤ 1365*u*L^2 := by nlinarith only [pay,smallA,one,decr]
  have squared := Nat.pow_le_pow_left bound 2
  have uu : u^2 ≤ p := Nat.sqrt_le' p
  have q := Nat.mul_le_mul_left (1365^2*L^4) uu
  have final_ : p ≤ 1365^2*L^4 := by
    apply Nat.le_of_mul_le_mul_right (c:=p) _ prime.pos
    nlinarith only [squared,q]
  omega

#print axioms maran_43_bits
end Erdos142PrimeRigidity
