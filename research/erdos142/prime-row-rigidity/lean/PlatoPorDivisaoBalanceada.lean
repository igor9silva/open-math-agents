import DivisaoBalanceadaDasLinhas
import CustoPeloMinimoMultiplo
import RigidezDoPlatoPrimo

/-! A balanced partition and lcm charges give a superpolylogarithmic lower
bound for the first prime offset. All thresholds below use integer logs. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau Erdos142PrimePlateau Erdos142FirstHorizon
set_option maxHeartbeats 2000000

theorem necessary_power {p j h : ℕ} {H : Finset ℕ} (prime : p.Prime) (hj : 1 ≤ j)
    (jt : j ≤ p.sqrt+1) (jp : j ≤ p) (depth : j ≤ 2^h) (fit : H ⊆ Icc 1 ((p-1)*p+j))
    (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2) :
    p ≤ (1024*bits p)^(2*(h+1)) := by
  let L := bits p
  let t := p.sqrt+1
  let R := p-1
  let J := j-1
  let N := R*p+j
  let Q := 8*(t+j+1)
  let W := Q+J+4
  let K := 16*(logFee p+1)
  have pp := prime.two_le
  have lp : 1 ≤ L := by dsimp [L,bits];omega
  have jj : J+1=j := by dsimp only [J];omega
  have room : R*p ≤ N := by dsimp [N];omega
  have budget' : H.card ≤ R+J := by dsimp only [R,J];omega
  have rt : p ≤ t*t := (Nat.lt_succ_sqrt p).le
  have r' : BandFee p N R (logFee p) := lcm_band_fee prime (show R<p by dsimp [R];omega) room
  obtain ⟨c,c1,cp,near⟩ := balanced_concentration (n:=h) prime (show R=p-1 from rfl) room hit budget' rt r' (by omega)
  rw [jj] at near
  change (missing p H c 0 R).card+W ≤ K^h*(2*W) at near
  obtain ⟨x,hx,same,kept⟩ := retained_in_column pp jp c1 cp hit budget
  have awayN := away_from_column prime.pos c1 cp budget' same
  have small : (away p x H).card ≤ K^h*(2*W) := by
    have jw : J ≤ W := by dsimp [W];omega
    omega
  have n2 : N ≤ 2*p^2 := by
    have le := Nat.mul_le_mul_right p (Nat.sub_le p 1)
    dsimp only [N,R];nlinarith only [le,jp,Nat.le_mul_self p]
  have fee := lcm_off_column prime (by simpa only [mul_comm p (p-1)] using room) n2 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 fit hit kept
  have capW : 2*W ≤ 58*t := by dsimp only [W,Q,J,t];omega
  have total := fee.trans (Nat.mul_le_mul_left _ (small.trans (Nat.mul_le_mul_left _ capW)))
  change p-1 ≤ (3*L+1)*(K^h*(58*t)) at total
  let A := 116*(3*L+1)*K^h
  have pay : p ≤ A*t := by
    have double_ : p ≤ 2*(p-1) := by omega
    dsimp only [A];nlinarith only [total,double_]
  have sqrtPos : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have t2 : t^2 ≤ 4*p := by
    have z := Nat.pow_le_pow_left (show p.sqrt+1 ≤ 2*p.sqrt by omega) 2
    dsimp only [t];nlinarith only [z,Nat.sqrt_le p]
  have cancel : p ≤ (2*A)^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=p)
    · nlinarith only [Nat.pow_le_pow_left pay 2,Nat.mul_le_mul_left (A^2) t2]
    · omega
  have kmax : K ≤ 1024*L := by dsimp only [K,logFee];change 16*(8*(2*L+2)+1) ≤ 1024*L;omega
  have amax : 2*A ≤ (1024*L)^(h+1) := by
    have coeff : 2*(116*(3*L+1)) ≤ 1024*L := by omega
    calc 2*A = (2*(116*(3*L+1)))*K^h := by dsimp only [A];ring
         _ ≤ (1024*L)*(1024*L)^h := Nat.mul_le_mul coeff (Nat.pow_le_pow_left kmax _)
         _ = _ := by rw [pow_succ,Nat.mul_comm]
  calc p ≤ (2*A)^2 := cancel
       _ ≤ ((1024*L)^(h+1))^2 := Nat.pow_le_pow_left amax _
       _ = _ := by rw [←pow_mul];congr 1;omega

/-- Every offset j up to 2^h stays on the plateau as soon as the displayed
inequality on h and the bit length of p holds. -/
theorem balanced_plateau {p j h : ℕ} (prime : p.Prime) (hj : 1 ≤ j) (height : j ≤ 2^h)
    (room : 2*(h+1)*(10+bits (bits p)) ≤ p.log2) : r p (p*(p-1)+j)=(p-1)^2 := by
  have pos := prime.pos
  have two : 2*h ≤ p.log2 := by nlinarith only [room,Nat.zero_le (h*bits (bits p)),Nat.zero_le (bits (bits p))]
  have root : 2^h ≤ p.sqrt := Nat.le_sqrt.mpr (by
    rw [←pow_add];apply (Nat.pow_le_pow_right (n:=2) (by decide) (show h+h ≤ p.log2 by omega)).trans (Nat.log2_self_le prime.ne_zero))
  have jp := height.trans (root.trans (Nat.sqrt_le_self p))
  apply plateau_of_no_transversal prime
  intro H fit hit cheap
  have upper := necessary_power prime hj (height.trans (root.trans (by omega))) jp height fit hit cheap
  have bitsPos : 0 < bits p := by dsimp [bits];omega
  have strict : bits p < 2^(bits (bits p)) := (Nat.log2_lt bitsPos.ne').mp (by dsimp [bits];omega)
  have base : 1024*bits p < 2^(10+bits (bits p)) := by rw [pow_add 2 10];exact Nat.mul_lt_mul_of_pos_left strict (by decide)
  have raised := Nat.pow_lt_pow_left base (show 2*(h+1)≠0 by omega)
  have lim := (Nat.pow_le_pow_right (n:=2) (by decide) room).trans (Nat.log2_self_le prime.ne_zero)
  rw [←pow_mul,show (10+bits (bits p))*(2*(h+1))=2*(h+1)*(10+bits (bits p)) by ring] at raised
  omega

theorem prime_wait_power {p h : ℕ} (prime : p.Prime) (hp : 3 ≤ p)
    (room : 2*(h+1)*(10+bits (bits p)) ≤ p.log2) : 2^h < firstFailure p-p*(p-1) := by
  have table := balanced_plateau prime (j:=2^h) (Nat.one_le_pow _ _ (by decide)) le_rfl room
  have start_ : start p ≤ p*(p-1)+2^h := by dsimp [start];rw [mul_comm (p-1) p];exact Nat.le_add_right _ _
  have switch := plateau_anywhere prime hp start_;omega

/-- An explicit sufficient threshold of 2^102 for Conjecture 4.2. -/
theorem maran_102_bits {p : ℕ} (prime : p.Prime) (large : 2^102 ≤ p) : w₂ p (p+2)=p*(p-1)+3 := by
  have lp : 102 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr large
  have pp : 3 ≤ p := by have := Nat.log2_le_self p;omega
  have numerical (k : ℕ) (lo : 7 ≤ k) : 6*(10+(k+1))+1 ≤ 2^k := by
    induction k,lo using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ];omega
  have bp : 0 < bits p := by dsimp [bits];omega
  have room : 6*(10+bits (bits p)) ≤ p.log2 := by
    by_cases small : (bits p).log2 ≤ 6
    · change 6*(10+((bits p).log2+1)) ≤ p.log2;omega
    · have bound := (numerical (bits p).log2 (by omega)).trans (Nat.log2_self_le bp.ne')
      change 6*(10+((bits p).log2+1))+1 ≤ p.log2+1 at bound
      change 6*(10+((bits p).log2+1)) ≤ p.log2;omega
  apply (fixed_offset prime pp 2).mpr
  simpa only [Nat.add_assoc] using balanced_plateau (h:=2) prime (j:=3) (by decide) (by decide) room

#print axioms balanced_plateau
#print axioms prime_wait_power
#print axioms maran_102_bits
end Erdos142PrimeRigidity
