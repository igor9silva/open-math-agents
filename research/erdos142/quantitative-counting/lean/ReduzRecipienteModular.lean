import GradesAfinsSobrePrimos
import ProdutosDeDigitosCurtos
import Mathlib.NumberTheory.Bertrand

/-! A cheap cover at an exponentially small rate forces a fixed multiple
of the true extremal bound on every interval. The parent estimate exploits
the modular pair probability together with the no-carry product at one scale. -/
namespace Erdos142ModularSampling
open Finset Real Erdos142Seven Erdos142DyadicGrid Erdos142ScaleLoss Erdos142TwoRounds
  Erdos142RepeatedGrids Erdos142CountingTransfer
set_option maxHeartbeats 2100000

theorem modular_size {k n h : ℕ} (hk : 3≤k) (hn : 0<n) (hp : 0<h)
    (room : 4*(k*h)≤Nat.log 2 n) {B : Finset ℕ} (inside : B⊆Icc 1 n) (cheap : Cheap k (rate h) B) :
    (B.card:ℝ) ≤ 8*((n:ℝ)*density k (width (Nat.log 2 n) k h)) := by
  obtain ⟨P,hP,big,bound⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
  letI : Fact P.Prime := ⟨hP⟩
  let j := Nat.log 2 n
  let m := width j k h
  let e := h*(k-1)
  let p := rate h
  have mp : 0 < m := by dsimp [m,width]; positivity
  have pp : 0<p := by dsimp [p,rate]; positivity
  have pu : p≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have pe : (2:ℝ)^e*p^(k-1)=1 := by
    dsimp [e,p,rate]; rw [pow_mul,one_div_pow]; field_simp
  have whole : m*2^(4*(k*h))=2^j := by
    dsimp [m,width]; rw [←pow_add,Nat.sub_add_cancel room]
  have cap : m*2^(1+e)≤n := calc
    _ ≤ m*2^(4*(k*h)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by
      have hs : k-1+1=k := by omega
      have eq : h*(k-1)+h=k*h := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,hs,Nat.mul_comm]
      dsimp [e]; omega))
    _ = 2^j := whole
    _ ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have mn : m≤n := (Nat.le_mul_of_pos_right m (Nat.two_pow_pos _)).trans cap
  have mz : m<P := by omega
  have zp : 0<(P:ℝ) := by exact_mod_cast (show 0<P by omega)
  have q : 0<(P:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<P by omega))
  have mm : 0<(m:ℝ) := by exact_mod_cast mp
  have raw := grid_estimate (P:=P) (by omega : 1<k) mp mz big inside pp pu cheap
  have natCap : m*2*2^e≤P-1 := by
    rw [Nat.mul_assoc,←Nat.pow_succ']
    have eq : e.succ = 1+e := by omega
    rw [eq]; omega
  have cost : (m:ℝ)*2*(2:ℝ)^e ≤ (P:ℝ)-1 := by
    have h : (m:ℝ)*2*(2:ℝ)^e ≤ ((P-1:ℕ):ℝ) := by exact_mod_cast natCap
    rwa [Nat.cast_sub (by omega : 1≤P),Nat.cast_one] at h
  have frac := mul_le_mul_of_nonneg_right cost (pow_nonneg pp.le (k-1))
  rw [mul_assoc,pe,mul_one] at frac
  have er : ((m:ℝ)-1)/(((P:ℝ)-1)*p^(k-1)) ≤ 1/2 :=
    (div_le_div_iff₀ (mul_pos q (pow_pos pp _)) (by norm_num)).mpr (by linarith only [frac])
  have a₀ : 0≤(m:ℝ)/(P:ℝ)*(B.card:ℝ) := by positivity
  have small := (mul_le_mul_of_nonneg_left (sub_le_sub_left er 1) a₀).trans raw
  have rearr : (B.card:ℝ) ≤ 2*(P:ℝ)*density k m := by
    unfold density
    rw [←mul_div_assoc]
    apply (le_div_iff₀ mm).mpr
    have id : (m:ℝ)/(P:ℝ)*(B.card:ℝ)*(1-1/2)=((B.card:ℝ)*m)/(2*(P:ℝ)) := by ring
    rw [id] at small
    exact ((div_le_iff₀ (by positivity)).mp small).trans_eq (by ring)
  have Pbound : (P:ℝ)≤4*(n:ℝ) := by exact_mod_cast (show P≤4*n by omega)
  have positive : 0≤density k m := by unfold density; positivity
  exact rearr.trans (by nlinarith only [mul_le_mul_of_nonneg_right Pbound positive])

theorem modular_parent {k n t : ℕ} (hk : 3≤k) (hn : 0<n) (large : 128*k≤t)
    (room : 128*k*t≤Nat.log 2 n) {B : Finset ℕ} (inside : B⊆Icc 1 n)
    (cheap : Cheap k (rate (32*t)) B) : (B.card:ℝ) ≤ 32*(2:ℝ)^(8*t)*(r k n:ℝ) := by
  have pos : 0<t := by omega
  have hroom : 4*(k*(32*t))≤Nat.log 2 n := by simpa only [show 4*(k*(32*t))=128*k*t by ring] using room
  have sq : 4*(k*(32*t))≤t^2 := by
    rw [show 4*(k*(32*t))=128*k*t by ring,pow_two]
    exact Nat.mul_le_mul_right _ large
  have bound := modular_size hk hn (by positivity) hroom inside cheap
  have ds := digit_loss hk hn (by positivity) hroom sq
  linarith only [bound,ds]

#print axioms modular_size
#print axioms modular_parent
end Erdos142ModularSampling
