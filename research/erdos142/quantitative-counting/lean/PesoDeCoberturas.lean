import PesosDeHipergrafos

/-! A nonnegative union bound for hypergraph weights, including overlapping
families. Used in the stopping and potential estimates of Campos--Samotij. -/
namespace CamposSamotij
open Finset
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem weight_by_cover {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (H : Graph) (T : Finset ι)
    (F : ι → Graph) (cover : ∀ E ∈ H, ∃ t ∈ T, E ∈ F t) :
    weight p H ≤ ∑ t ∈ T, weight p (F t) := by
  classical
  have one (E : Edge) (he : E ∈ H) : p^E.card ≤ ∑ t ∈ T, if E ∈ F t then p^E.card else 0 := by
    obtain ⟨t,ht,inc⟩ := cover E he
    calc
      _ = (if E ∈ F t then p^E.card else 0) := by simp [inc]
      _ ≤ _ := single_le_sum (f:=fun i => if E ∈ F i then p^E.card else 0)
        (fun i _ => by split <;> positivity) ht
  calc
    weight p H ≤ ∑ E ∈ H, ∑ t ∈ T, if E ∈ F t then p^E.card else 0 := sum_le_sum one
    _ = ∑ t ∈ T, weight p (H.filter (fun E => E ∈ F t)) := by
      rw [sum_comm]
      simp only [weight,sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      exact weight_mono hp (fun E he => (mem_filter.mp he).2)

theorem weight_union_disjoint (p : ℝ) {H F : Graph} (d : Disjoint H F) :
    weight p (H∪F)=weight p H+weight p F := by
  unfold weight
  exact sum_union d

/-- The formal cheap-cover condition for a general finite hypergraph. -/
def CoveredCheaply (H : Graph) (p : ℝ) (C : Edge) : Prop :=
  ∃ G : Graph, (∀ E ∈ G, E ⊆ C ∧ 2 ≤ E.card) ∧
    (∀ A ∈ H, A ⊆ C → HasEdge G A) ∧ weight p G ≤ p*(C.card:ℝ)

theorem covered_trans {H F : Graph} {p : ℝ} {C : Edge}
    (covers : ∀ A ∈ H, HasEdge F A) (h : CoveredCheaply F p C) : CoveredCheaply H p C := by
  obtain ⟨G,spec,small,cost⟩ := h
  refine ⟨G,spec,?_,cost⟩
  intro A ha inc
  obtain ⟨E,he,sub⟩ := covers A ha
  obtain ⟨Y,hy,le⟩ := small E he (sub.trans inc)
  exact ⟨Y,hy,le.trans sub⟩

#print axioms weight_by_cover
end CamposSamotij
