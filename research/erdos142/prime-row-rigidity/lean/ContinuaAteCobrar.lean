import AlturaDaContinuacao
import OrigemDoPolinomioDeLinhas

/-! Either the Newton polynomial reaches a prescribed last full row or an
intermediate prefix pays for its length out of its actual row surplus. -/
namespace Erdos142Continuation
open Finset Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2600000

theorem extend_or_charge {p N v T K m : ℕ} {H : Finset ℕ} {A : ℕ → ℤ}
    (pp : 0 < p) (fit : H⊆Icc 1 N) (heightN : N ≤ p^2) (room : (v+K)*p ≤ N)
    (hit : hits p N H) (tk : T ≤ K) (large : 2^40 ≤ T) (long : 66*bits p ≤ T)
    (one : 1 ≤ m) (deg : m+2+2*bits p ≤ 16*bits p)
    (init : matched p v T H (form A m) ∧ ∀ d,d.Prime → d ≤ T → reflectsResidues (form A m) d) :
    matched p v K H (form A m) ∨
      ∃ s,T < s ∧ s ≤ K ∧ s ≤ 65*bits p*rowSurplus p v s H := by
  by_cases charged : ∃ s,T < s ∧ s ≤ K ∧ s ≤ 65*bits p*rowSurplus p v s H
  · exact Or.inr charged
  left
  let L:=bits p
  let M:=2^(16*L)
  have lp : 0 < L := Nat.zero_lt_succ _
  have height : 2^(m+2)*N ≤ M := by
    have power : p ≤ 2^L := Nat.lt_log2_self.le
    have sq := heightN.trans (Nat.pow_le_pow_left power 2)
    rw [←pow_mul,Nat.mul_comm L 2] at sq
    calc
      _ ≤ 2^(m+2)*2^(2*L) := Nat.mul_le_mul_left _ sq
      _ = 2^(m+2+2*L) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) deg
  have advance (k : ℕ) (start_ : T ≤ k) (end_ : k ≤ K) :
      matched p v k H (form A m) ∧ ∀ d,d.Prime → d ≤ k → reflectsResidues (form A m) d := by
    induction k,start_ using Nat.le_induction with
    | base => exact init
    | succ k tk ih =>
      obtain ⟨prev,sep⟩ := ih (by omega)
      let E:=rowSurplus p v (k+1) H
      have scale : 2*(16*L*(1+E)) < k := by
        by_contra! low
        have spread : 2*(16*L*(1+E))=32*L+32*(L*E) := by ring
        have ep : 0 < E := by
          by_contra! zero
          rw [show E=0 by omega] at low
          dsimp only [L] at *;simp only [add_zero,mul_one] at low
          omega
        have extra : L ≤ L*E := Nat.le_mul_of_pos_right L ep
        have cost : k+1 ≤ 65*L*E := by
          rw [Nat.mul_assoc];have non := Nat.mul_pos lp ep;omega
        exact charged ⟨k+1,by omega,end_,cost⟩
      have cut : m*E < k := by
        have factor : m ≤ 16*L := by dsimp only [L];omega
        have le := Nat.mul_le_mul_right E factor
        have note : 2*(16*L*(1+E))=32*L+2*(16*L*E) := by ring
        omega
      have low : m < k := by dsimp only [L] at *;omega
      have box := (Nat.mul_le_mul_right p (Nat.add_le_add_left end_ v)).trans room
      apply continuation_step pp box hit prev sep (fun y hy => (extrapolated_distances fit low prev y hy).trans height)
        (show 0 < M by dsimp only [M];positivity) (primorial_budget (large.trans tk) scale) one cut
      intro prime
      let : Fact (k+1).Prime:=⟨prime⟩
      exact form_model A (by omega)
  exact (advance K tk le_rfl).1

#print axioms extend_or_charge
end Erdos142Continuation
