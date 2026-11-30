import IntervaloComUmUnicoOtimo
import ClassificaOtimos7
import ClassificaOtimos13
import CompletaLista19
import CompletaLista23
import CompletaLista31
import CompletaLista37

/-! Conjecture 4.1 of Maran, Reddy, Sharma and Tripathi, with its
neighboring mixed number and all extremizers on the last colorable interval.
The exceptional families at 7 and 13 are listed in PadroesDosOtimosPequenos. -/
namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeExtremal Erdos142MixedPlateau Erdos142Seven
set_option maxHeartbeats 2500000

private theorem five_le {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) : 5≤p := by
  have low := prime.two_le
  by_contra! high
  interval_cases p <;> first
    | exact comp (by decide)
    | (obtain ⟨i,h⟩ := odd; omega)

theorem classified_all {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    Classified p := by
  by_cases large : 41≤p
  · exact classified_from_41 prime large comp
  have low := five_le prime odd comp
  have table : ∀ t : Fin 41, t.val.Prime → 5≤t.val → ¬(t.val+2).Prime →
      t.val=7 ∨ t.val=13 ∨ t.val=19 ∨ t.val=23 ∨ t.val=31 ∨ t.val=37 := by decide +kernel
  have cases : p=7 ∨ p=13 ∨ p=19 ∨ p=23 ∨ p=31 ∨ p=37 := table ⟨p,by omega⟩ prime low comp
  rcases cases with h|h|h|h|h|h
  · subst p; exact listed_7
  · subst p; exact listed_13
  · subst p; exact listed_19
  · subst p; exact listed_23
  · subst p; exact listed_31
  · subst p; exact listed_37

/-- Maran et al., Conjecture 4.1, for every odd prime in its stated domain. -/
theorem maran_composite_diagonal {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    w₂ (p+2) (p+2)=p*(p+1)+3 :=
  threshold_of_list prime (five_le prime odd comp) (classified_all prime odd comp)

theorem neighboring_mixed_number {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    w₂ (p+2) (p+1)=p*(p+1)+2 :=
  previous_mixed prime (five_le prime odd comp) (classified_all prime odd comp)

theorem composite_extremal_values {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    r (p+2) (p*(p+1))=p*p ∧ r (p+2) (p*(p+1)+1)=p*p+1 ∧
    r (p+2) (p*(p+1)+2)=p*p+1 ∧ r (p+2) (p*(p+1)+3)=p*p+1 :=
  four_values prime (five_le prime odd comp) (classified_all prime odd comp)

theorem composite_optimal_family {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    optimizers p=(holeFamily p).image (fun H => Icc 1 (p*(p+1)+2)\H) :=
  family_of_list prime (five_le prime odd comp) (classified_all prime odd comp)

theorem composite_optimal_count {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    (optimizers p).card=2*(p+2)+(if p=7 then 11 else if p=13 then 1 else 0) :=
  count_of_list prime (five_le prime odd comp) (classified_all prime odd comp)

theorem composite_previous_unique {p : ℕ} (prime : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    ∃! S : Finset ℕ, S⊆Icc 1 (p*(p+1)+1) ∧ (S:Set ℕ).IsAPOfLengthFree (p+2) ∧ S.card=p*p+1 := by
  have hp := five_le prime odd comp
  obtain ⟨fit,free,size,_⟩ := previous_witness prime hp
  exact ⟨previousSet p,⟨fit,free,size⟩,fun S h =>
    unique_previous prime hp (classified_all prime odd comp) h.1 h.2.1 h.2.2⟩

#print axioms maran_composite_diagonal
#print axioms neighboring_mixed_number
#print axioms composite_extremal_values
#print axioms composite_optimal_family
#print axioms composite_optimal_count
#print axioms composite_previous_unique
end Erdos142OptimizerSearch
