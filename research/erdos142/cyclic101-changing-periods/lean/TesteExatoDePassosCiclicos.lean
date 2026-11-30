import CertificaCortesDePeriodo

/-! On bounded words, the cyclic rotation test is equivalent to the
mathematical absence of nonzero-step four-term progressions. -/
namespace Erdos142ExactCyclicTest
open Finset Erdos142CyclicWords Erdos142CutCertificate Erdos142Periodic Erdos142Transfer

private theorem clear_step {m w d : ℕ} (bounded : w<2^m) (g : Good m (digits m w))
    (pos : 0<d) (below : d<m) : starts m w d=0 := by
  have hm : 0<m := by omega
  apply Nat.eq_of_testBit_eq
  intro a
  rw [Nat.zero_testBit]
  by_cases small : a<m
  · apply Bool.eq_false_iff.mpr
    intro hit
    simp only [starts,Nat.testBit_and,bit_turn w small (Nat.mod_lt _ hm),Nat.add_mod_mod,
      Bool.and_eq_true] at hit
    obtain ⟨x,hx,missing⟩ := g a d small pos below
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [Nat.mod_eq_of_lt small] at missing
      exact missing (mem_filter.mpr ⟨mem_range.mpr small,hit.1.1.1⟩)
    · exact missing (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),hit.1.1.2⟩)
    · exact missing (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),hit.1.2⟩)
    · exact missing (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),hit.2⟩)
  · have off := Nat.testBit_lt_two_pow (i:=a)
      (bounded.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [starts,Nat.testBit_and,off]

private theorem every_window {m w : ℕ} (h : ∀d,0<d → d<m → starts m w d=0)
    (level first : ℕ) : window m w level first=true := by
  induction level generalizing first with
  | zero =>
    by_cases zero : first=0
    · simp [window,zero]
    by_cases small : first<m
    · simp [window,h first (by omega) small]
    · simp [window,Nat.le_of_not_gt small]
  | succ level ih => simp [window,ih]

theorem exact_test {m w level : ℕ} (room : m≤2^level) (bounded : w<2^m) :
    window m w level 0=true ↔ CyclicFree 4 m (Lift ((digits m w):Set ℕ)) :=
  ⟨cyclic_of_window room,fun good =>
    every_window (fun _ pos below=>clear_step bounded (good_of_cyclic good) pos below) level 0⟩

#print axioms exact_test
end Erdos142ExactCyclicTest
