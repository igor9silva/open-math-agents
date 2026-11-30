import SextasPotencias3259

namespace CyclicGap
open Erdos142CyclicWords
set_option exponentiation.threshold 4000

/-- Mark every origin from which a low digit is visible in this window. -/
def cover (n W offset : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cover n W offset k ||| turn n ((offset+k)%n) W

theorem one_digit {n W offset x : ℕ} (hx : x<n) (k : ℕ)
    (marked : (cover n W offset k).testBit x=true) :
    ∃ i<k, W.testBit ((x+offset+i)%n)=true := by
  induction k with
  | zero => simp [cover] at marked
  | succ k ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true_iff] at marked
    rcases marked with earlier | last
    · obtain ⟨i,hi,hit⟩ := ih earlier
      exact ⟨i,Nat.lt_succ_of_lt hi,hit⟩
    · refine ⟨k,Nat.lt_succ_self _,?_⟩
      rw [bit_turn _ hx (Nat.mod_lt _ (by omega)),Nat.add_mod_mod,←Nat.add_assoc] at last
      exact last

private theorem mask : (cover 3259 SextasPotencias3259.word 3205 54) &&& (2^3259-1) =
    2^3259-1 := by decide +kernel

private theorem fits : SextasPotencias3259.word < 2^3206 := by decide +kernel

theorem locates (s : Fin 3259) : ∃ i : Fin 54,
    let r := (s.val+3205+i.val)%3259
    r<3206 ∧ SextasPotencias3259.word.testBit r=true := by
  have bits := congrArg (fun w : ℕ => w.testBit s.val) mask
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,s.isLt,decide_true,Bool.and_true] at bits
  obtain ⟨i,hi,hbit⟩ := one_digit s.isLt 54 bits
  refine ⟨⟨i,hi⟩,?_,hbit⟩
  by_contra! wrong
  have larger := Nat.pow_le_pow_right (by decide : 0<2) wrong
  rw [Nat.testBit_lt_two_pow (fits.trans_le larger)] at hbit
  contradiction

#print axioms locates
end CyclicGap
