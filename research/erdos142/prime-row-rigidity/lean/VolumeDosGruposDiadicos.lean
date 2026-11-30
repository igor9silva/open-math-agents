import GruposDePrimosNaFaixa
import Mathlib.NumberTheory.Chebyshev

/-! Two estimates for the number of group representatives in each
dyadic prime shell. The first gives harmonic decay; the second gives
the global density saving. All rounding is explicit. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2400000

def width (L k h : ℕ) := max 1 (L/(64*k*(h+1)))
def shell (p L h : ℕ) := (Nat.primesLE (p-1)).filter (fun q => L/2048 < q ∧ q.log2=h)
noncomputable def leaders (p L k h : ℕ) :=
  (shell p L h).image (representative (shell p L h) (width L k h))

theorem shell_info {p L h q : ℕ} (hq : q∈shell p L h) :
    q.Prime ∧ L/2048 < q ∧ 2^h ≤ q ∧ q < 2^(h+1) := by
  obtain ⟨base,large,idx⟩:=mem_filter.mp hq
  have prime:=Nat.prime_of_mem_primesLE base
  exact ⟨prime,large,idx ▸ Nat.log2_self_le prime.ne_zero,idx ▸ Nat.lt_log2_self⟩

theorem shell_volume (p L h : ℕ) : (h+1)*(shell p L h).card ≤ 8*2^h := by
  let S:=shell p L h
  by_cases ne : S.Nonempty
  · obtain ⟨q,hq⟩:=ne
    obtain ⟨prime,_,_,cap⟩:=shell_info hq
    have qt:=prime.two_le
    have hp : 0 < h := by by_contra! zero;simp [show h=0 by omega] at cap;omega
    have ln2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    have le (q : ℕ) (hq : q∈S) : (h:ℝ)*Real.log 2 ≤ Real.log q := by
      have low := (shell_info hq).2.2.1
      have re : (2:ℝ)^h ≤ q := by exact_mod_cast low
      simpa only [Real.log_pow] using Real.log_le_log (by positivity) re
    have inc : S⊆Nat.primesLE (2^(h+1)) := by
      intro q hq;have vals:=shell_info hq;exact Nat.mem_primesLE.mpr ⟨vals.2.2.2.le,vals.1⟩
    have bound := (sum_le_sum le).trans (sum_le_sum_of_subset_of_nonneg inc (fun q hq _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos)))
    simp only [sum_const,nsmul_eq_mul,←Chebyshev.theta_eq_sum_primesLE_log] at bound
    have up:=bound.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
    have ln4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
    rw [ln4] at up
    push_cast at up
    rw [pow_succ] at up
    have first : (h:ℝ)*S.card ≤ 4*(2:ℝ)^h := by
      apply (mul_le_mul_iff_of_pos_right ln2).mp
      linarith only [up,show (h:ℝ)*S.card*Real.log 2=S.card*(h*Real.log 2) by ring,
        show 4*(2:ℝ)^h*Real.log 2=(2*Real.log 2)*(2^h*2) by ring]
    have nat : h*S.card ≤ 4*2^h := by exact_mod_cast first
    have count : S.card ≤ h*S.card := Nat.le_mul_of_pos_left _ hp
    change (h+1)*S.card ≤ _
    rw [Nat.succ_mul];omega
  · change (h+1)*S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne];simp

theorem width_cost (L k h : ℕ) : k*((h+1)*(width L k h-1)) ≤ L/64 := by
  have cheap : width L k h-1 ≤ L/(64*k*(h+1)) :=
    Nat.sub_le_iff_le_add.mpr (max_le (Nat.succ_pos _) (Nat.le_succ _))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  calc
    _ = (width L k h-1)*(64*k*(h+1)) := by ring
    _ ≤ (L/(64*k*(h+1)))*(64*k*(h+1)) := Nat.mul_le_mul_right _ cheap
    _ ≤ _ := Nat.div_mul_le_self ..

theorem leader_volume (p L h : ℕ) {k : ℕ} (kp : 0 < k) :
    (h+1)*(leaders p L k h).card ≤ 8*2^h ∧ L*(leaders p L k h).card ≤ 5120*k*2^h := by
  let S:=shell p L h
  let K:=width L k h
  let R:=leaders p L k h
  have first := shell_volume p L h
  have mono : R.card ≤ S.card := card_image_le
  refine ⟨(Nat.mul_le_mul_left _ mono).trans first,?_⟩
  by_cases ne : S.Nonempty
  · obtain ⟨q,hq⟩:=ne
    have info:=shell_info hq
    have far : L < 2^(h+1)*2048 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2048)).mp (info.2.1.trans info.2.2.2)
    rw [pow_succ] at far
    let B:=64*k*(h+1)
    have bp : 0 < B := by dsimp [B];positivity
    have wide : 1 ≤ K := le_max_left ..
    have floor_ : L/B ≤ K := le_max_right ..
    have rem := Nat.mod_lt L bp
    have eq := Nat.mod_add_div L B
    have extra : L < (L/B+1)*B := by rw [Nat.succ_mul,Nat.mul_comm (L/B) B];omega
    have cheap : L ≤ (128*k*(h+1))*K := by
      calc
        _ ≤ (L/B+1)*B := extra.le
        _ ≤ (2*K)*B := Nat.mul_le_mul_right B (by omega)
        _ = _ := by dsimp only [B];ring
    have count := representative_count S K
    change R.card ≤ S.card/K+1 at count
    have paid : (R.card-1)*K ≤ S.card :=
      (Nat.mul_le_mul_right K (Nat.sub_le_iff_le_add.mpr count)).trans (Nat.div_mul_le_self ..)
    have mass : L*(R.card-1) ≤ 1024*k*2^h := calc
      _ ≤ (128*k*(h+1)*K)*(R.card-1) := Nat.mul_le_mul_right _ cheap
      _ = (128*k)*((h+1)*((R.card-1)*K)) := by ring
      _ ≤ (128*k)*((h+1)*S.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ paid)
      _ ≤ (128*k)*(8*2^h) := Nat.mul_le_mul_left _ first
      _ = _ := by ring
    have cost := Nat.mul_le_mul_right (2^h) (by omega : 1 ≤ k)
    change L*R.card ≤ _
    by_cases zero : R.card=0
    · simp [zero]
    have sum := congrArg (L*·) (show R.card-1+1=R.card by omega)
    rw [Nat.mul_add,Nat.mul_one] at sum
    simp only [Nat.mul_assoc,one_mul] at mass cost ⊢
    omega
  · have empty := not_nonempty_iff_eq_empty.mp ne
    change _*(S.image _).card ≤ _
    rw [empty];simp

#print axioms leader_volume
#print axioms width_cost
end Erdos142Adaptive
