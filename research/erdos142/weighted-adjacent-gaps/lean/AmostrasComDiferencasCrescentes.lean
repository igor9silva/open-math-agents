import DiferencasCrescentesEmBlocos
import Mathlib.Analysis.PSeries

/-! A logarithmic lower bound on the dyadic parameter pays for summable
exceptions. Any divergent reciprocal sample retains divergent mass at
the simultaneous, shell-dependent gap threshold. -/
namespace Erdos142GrowingGaps
open Finset Filter Erdos142Seven Erdos142Adjacent
open scoped Topology
set_option maxHeartbeats 2000000

theorem envelope_summable {q : ℕ→ℕ}
    (price : ∀ᶠ j in atTop, 2*(Nat.log 2 (j+1)+1) ≤ q j) : Summable (envelope q) := by
  obtain ⟨J,after⟩:=eventually_atTop.mp price
  let f (n : ℕ):ℝ:=2/(n:ℝ)^2
  have base : Summable f := by
    simpa only [f,mul_one_div] using (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (2:ℝ)
  apply (summable_nat_add_iff J).mp
  apply Summable.of_nonneg_of_le (fun i => by dsimp [envelope];positivity) _ ((summable_nat_add_iff (J+1)).mpr base)
  intro i
  let j:=i+J
  have hi:=Nat.lt_pow_succ_log_self (by decide : 1<2) (j+1)
  have cap:=Nat.pow_le_pow_right (by decide : 0<2) (after j (by dsimp [j];omega))
  have dbl : (j+1)^2 ≤ 2^(q j) := calc
    _ ≤ (2^(Nat.log 2 (j+1)+1))^2 := Nat.pow_le_pow_left hi.le _
    _ = 2^(2*(Nat.log 2 (j+1)+1)) := by rw [←pow_mul,Nat.mul_comm 2]
    _ ≤ _ := cap
  have bound : ((j+1:ℕ):ℝ)^2 ≤ (2:ℝ)^(q j) := by exact_mod_cast dbl
  change 2/(2:ℝ)^(q j) ≤ 2/((i+(J+1):ℕ):ℝ)^2
  rw [show i+(J+1)=j+1 by rfl]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) bound

noncomputable def harmonicSample (S : Set ℕ) (n : ℕ) : ℝ := by
  classical exact if n∈S then 1/(n:ℝ) else 0

theorem divergent_growing_sample {k : ℕ} {q : ℕ→ℕ} (hk : 3 ≤ k) (event : ∀ᶠ j in atTop,ready k q j)
    (conv : Summable (envelope q)) (B a : ℕ) {S : Set ℕ} (div : ¬Summable (harmonicSample S)) :
    ¬Summable (harmonicSample {n∈S | ¬small k B a (gapScale (q (Nat.log 2 n))) n}) := by
  classical
  have finite_:= (summable_and_uniform hk event conv).1 B a
  intro good
  apply div
  apply Summable.of_nonneg_of_le (fun n => by unfold harmonicSample;split_ifs <;> positivity) _ (good.add finite_)
  intro n
  by_cases mem : n∈S <;> by_cases bad : small k B a (gapScale (q (Nat.log 2 n))) n <;>
    simp [harmonicSample,reciprocal,mem,bad]

#print axioms envelope_summable
#print axioms divergent_growing_sample
end Erdos142GrowingGaps
