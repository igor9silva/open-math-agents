import GanhoLogaritmicoNaGrade
import HorizonteDosSucessoresPrimos
import LimiarDeMaranNoPlato

/-! A logarithmic surplus above the mixed-number lower bound at a fixed
fraction of a prime row, and an O(p/log p) upper bound on the first
incompatible horizon at the even length p+1. -/
namespace Erdos142Adaptive
open Erdos142Seven Erdos142MixedPlateau Erdos142ManyCenters Erdos142FirstHorizon Erdos142PrimeRigidity
set_option maxHeartbeats 2400000

private theorem room_for_gain {b k t j c m : ℕ} (hk : 0 < k)
    (ht : b+(k-1)=t) (hc : k+j ≤ c) : t+j ≤ b+c+m-1 := by omega

private theorem saved_holes {b c m n v : ℕ} (hc : 0 < c)
    (hn : n=b+c+m-1) (gain : b+m ≤ v) : n-v < c := by omega

theorem mixed_gain_profile : ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
    ∀ k ≥ p, ∀ j < p, ∀ c ≥ k+j,
    (k-1)*(p-1)+c+j*bits p/(C*p) ≤ w₂ k c := by
  obtain ⟨C,P,C1,gain⟩:=gain_profile
  refine ⟨C,P,C1,fun p hp prime k pk j jp c hc => ?_⟩
  let m:=j*bits p/(C*p)
  let b:=(k-1)*(p-1)
  let n:=b+c+m-1
  have pp:=prime.one_lt
  have id_ := congrArg ((k-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one] at id_
  change b+(k-1)=(k-1)*p at id_
  have room : (k-1)*p+j ≤ n := room_for_gain (m:=m) (prime.pos.trans_le pk) id_ hc
  have mono:=ProgressionProduct.maxCard_monotone k room
  have achieved : b+m ≤ r k n := (gain p hp prime k pk j jp).trans mono
  have insufficient : holes k n < c := saved_holes (b:=b) (m:=m) (n:=n)
    (v:=r k n) (by omega) rfl achieved
  have more : ¬w₂ k c ≤ n := fun h => insufficient.not_ge ((threshold (k:=k) (c:=c) (n:=n) (by omega)).mp h)
  change b+c+m ≤ w₂ k c
  dsimp only [n] at more;omega

theorem successor_log_upper : ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
    (firstFailure (p+1)-p^2)*bits p ≤ C*p := by
  obtain ⟨C,P,C1,gain⟩:=simultaneous_gains
  refine ⟨3*C+1,max P (2^(6*C+2)),by omega,fun p threshold prime => ?_⟩
  have Pp : P ≤ p := (le_max_left ..).trans threshold
  have high : 6*C+2 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr ((le_max_right ..).trans threshold)
  let L:=bits p
  let j:=3*C*p/L+1
  have Lp : L ≤ p := (Nat.log2_lt prime.ne_zero).mpr Nat.lt_two_pow_self
  have big : 6*C+2 ≤ L := high.trans (Nat.le_succ _)
  have floor_:=Nat.div_mul_le_self (3*C*p) L
  have jp : j < p := by
    by_contra! opp
    have enough:=Nat.mul_le_mul_right L (show p-1 ≤ 3*C*p/L by dsimp only [j] at opp;omega)
    have prod:=Nat.mul_le_mul_left (p-1) big
    have eq:=congrArg (·*L) (Nat.sub_add_cancel (show 1 ≤ p from prime.pos))
    rw [Nat.add_mul,Nat.one_mul] at eq
    have overshoot:=Nat.mul_le_mul_right p big
    nlinarith only [enough,floor_,eq,Lp,overshoot,prime.pos,Nat.zero_le (C*p)]
  have paid : C*3*p ≤ j*L := by
    have parts:=Nat.mod_add_div (3*C*p) L
    have rem:=Nat.mod_lt (3*C*p) (show 0 < L by omega)
    dsimp only [j];rw [Nat.succ_mul,mul_comm (3*C*p/L) L];rw [mul_comm C 3];omega
  have win:=gain p Pp prime (p+1) (Nat.le_succ _) j jp 3 paid
  simp only [Nat.add_sub_cancel] at win
  have j1 : 1 ≤ j := Nat.succ_pos _
  have raw:=successor_trigger prime jp.le j1 win
  have small : firstFailure (p+1)-p^2 ≤ j := Nat.sub_le_iff_le_add.mpr (by
    simpa only [pow_two,Nat.add_comm] using raw)
  have lim:=Nat.mul_le_mul_right L small
  have cost : j*L ≤ (3*C+1)*p := calc
    j*L = (3*C*p/L)*L+L := Nat.succ_mul ..
    _ ≤ 3*C*p+p := Nat.add_le_add floor_ Lp
    _ = (3*C+1)*p := (Nat.succ_mul ..).symm
  exact lim.trans cost

#print axioms mixed_gain_profile
#print axioms successor_log_upper
end Erdos142Adaptive
