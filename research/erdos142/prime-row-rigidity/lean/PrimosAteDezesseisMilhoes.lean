import Mathlib.NumberTheory.Bertrand

/-! Finite prime witnesses for the small arguments of the interval estimate. -/
namespace Erdos142ShortPrime
set_option maxHeartbeats 3000000

private theorem cover_step {k H : ℕ} (p : ℕ) (pr : p.Prime) (cover : 3*(H-1) < 4*p)
    (small : k < p → ∃ s : ℕ,s.Prime ∧ 3*k < 4*s ∧ s≤k) :
    k < H → ∃ s : ℕ,s.Prime ∧ 3*k < 4*s ∧ s≤k := by
  intro cap
  by_cases fits : p≤k
  · exact ⟨p,pr,by omega,fits⟩
  · exact small (by omega)

theorem finite_period {k : ℕ} (hk : 11≤k) (cap : k < 16*4^10) :
    ∃ s : ℕ,s.Prime ∧ 3*k < 4*s ∧ s≤k := by
  revert cap
  open Lean Elab Tactic in
  run_tac do
    for p in [14212031, 10659029, 7994299, 5995729, 4496801, 3372601, 2529463, 1897099, 1422833, 1067137, 800357, 600269, 450209, 337661, 253247, 189949, 142469, 106853, 80141, 60107, 45083, 33829, 25373, 19037, 14281, 10711, 8039, 6029, 4523, 3407, 2557, 1933, 1459, 1097, 823, 617, 463, 349, 263, 199, 151, 113, 89, 71, 53, 41, 31, 23, 17, 13, 11] do
      let p : Term := quote p
      evalTactic <| ←`(tactic| apply cover_step $p (by norm_num1) (by decide))
  intro impossible
  omega

#print axioms finite_period
end Erdos142ShortPrime
