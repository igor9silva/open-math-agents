import UmaExcecao7318
import ProdutoDasSextasPotencias

namespace SixthPowerIntervals
open Erdos142Transfer Finset

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard 4

private theorem card_le {U : Finset ℕ} {N : ℕ} (sub : U⊆Icc 1 N)
    (free : (U : Set ℕ).IsAPOfLengthFree 4) : U.card ≤ r N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨(Icc 1 N : Finset ℕ).card,?_⟩
    rintro _ ⟨T,hT,_,rfl⟩
    exact card_le_card hT
  · exact ⟨U,sub,free,rfl⟩

private theorem monotone : Monotone r := by
  intro M N bound
  apply csSup_le'
  rintro _ ⟨T,sub,free,rfl⟩
  exact card_le (sub.trans (Icc_subset_Icc_right bound)) free

private theorem one : 1≤r 1 := by
  have safe : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    apply (lift_free_iff (by decide) _).1
    rintro ⟨a,d,hd,run⟩
    obtain ⟨u,hu,e0⟩ := run 0 (by decide) (by decide)
    obtain ⟨v,hv,e1⟩ := run 1 (by decide) (by decide)
    simp only [Finset.mem_coe,Finset.mem_singleton] at hu hv
    subst u
    subst v
    simp at e0 e1
    omega
  simpa using card_le (N:=1) (U:={1}) (by simp) safe

theorem at_6465 : 1088≤r 6465 := by
  have a := Nat.mul_le_mul_left 1088 one
  exact (by simpa using a : 1088≤1088*r 1).trans (by simpa using ProdutoDasSextasPotencias.interval 1)

theorem at_7318 : 1089≤r 7318 := by
  have a := Nat.mul_le_mul_left 1089 one
  exact (by simpa using a : 1089≤1089*r 1).trans (by simpa using UmaExcecao7318.interval 1)

/-- Comparison at the endpoint of the previous 970-point recurrence. -/
theorem at_old_endpoint (t : ℕ) : 1089*r t ≤ r ((t-1)*10201+7651) :=
  (UmaExcecao7318.interval t).trans (monotone (by omega))

#print axioms at_6465
#print axioms at_7318
#print axioms at_old_endpoint
end SixthPowerIntervals
