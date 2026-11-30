import DiagonalCompostaDesdeQuarentaSete

/-! Two distances cannot cover all steps up to the rounded quarter of p.
The three finite interval tests also cover the composite values of p. -/
namespace Erdos142NearDiagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

private theorem test {p A M n : ℕ} (size : p ≤ M) (fits : n ≤ A)
    (impossible : searchCover M 2 ((List.range n).map Nat.succ)=false) : ¬StepCover p A 2 := by
  apply cover_test size _ impossible
  intro d h
  obtain ⟨i,within,rfl⟩:=List.mem_map.mp h
  have := List.mem_range.mp within
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem small : searchCover 42 2 ((List.range 10).map Nat.succ)=false := by decide +kernel
private theorem middle : searchCover 120 2 ((List.range 11).map Nat.succ)=false := by decide +kernel
private theorem wide : searchCover 511 2 ((List.range 16).map Nat.succ)=false := by decide +kernel

theorem no_quarter_cover {p : ℕ} (low : 37 ≤ p) : ¬StepCover p ((p+3)/4) 2 := by
  by_cases b : p ≤ 42
  · exact test b (by omega) small
  by_cases c : p ≤ 120
  · exact test c (by omega) middle
  by_cases d : p ≤ 511
  · exact test d (by omega) wide
  intro cover
  have fee:=step_cover_bits (by omega : 0<p) (by omega : (p+3)/4<p) cover
  have bits9 : 9 ≤ p.log2 := (Nat.le_log2 (by omega : p≠0)).mpr (by omega)
  have growth (s : ℕ) (hi : 9 ≤ s) : 20*(s+1)+12<2^s := by
    induction s,hi using Nat.le_induction with
    | base => decide
    | succ s bound ih => rw [pow_succ];omega
  have bound:=(growth _ bits9).trans_le (Nat.log2_self_le (by omega : p≠0))
  dsimp only [bits] at fee;omega

#print axioms no_quarter_cover
end Erdos142NearDiagonal
