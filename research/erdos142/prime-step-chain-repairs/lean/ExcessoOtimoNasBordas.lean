import OrcamentoNasDuasBordas
import ContagemDeResiduosNasBordas

/-! For every offset the j−1 unmatched-hole allowance is attained at
step p−1. The same holes cover every step coprime to p. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2200000

theorem sharp_fringe_allowance {p j : ℕ} (hp : 2≤p) (positive : 0<j) (small : j<p) :
    ∃ H : Finset ℕ,H⊆range (p*(p-1)+j) ∧ H.card=p+j-2 ∧
      (∀ e,Nat.Coprime e p→HitsStep p e (p*(p-1)+j) H) ∧
      (leftF j H).card=j-1 ∧ (rightF (p*(p-1)) H).card=0 := by
  let w:=p*(p-1)
  let B:=grid p (w+j) (p-1)
  let extra:=range (j-1)
  have label : p-1<p := by omega
  have base : B.card=p-1 := by
    have c:=grid_card (q:=p-1) label small
    simpa only [B,w,Nat.mul_comm (p-1) p,if_neg (by omega : ¬p-1<j),Nat.add_zero] using c
  have boundary {x : ℕ} (h : x∈B) : j≤x ∧ x<w := by
    obtain ⟨hx,hr⟩:=mem_filter.mp h
    have hN:=mem_range.mp hx
    have head : j≤x := by
      by_contra! low
      rw [Nat.mod_eq_of_lt (by omega : x<p)] at hr
      omega
    refine ⟨head,?_⟩
    by_contra! tail
    have delta : x-w<p := by omega
    have repr : x=w+(x-w) := by omega
    have rem : x%p=x-w := by
      conv_lhs => rw [repr]
      simp only [w,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt delta]
    omega
  have disj : Disjoint B extra := by
    rw [disjoint_left];intro x hb he
    have left:=(boundary hb).1
    have :=mem_range.mp he
    omega
  have wide : p≤w := by
    have h:=Nat.mul_le_mul_left p (show 1≤p-1 by omega)
    simpa only [Nat.mul_one] using h
  refine ⟨B∪extra,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).1
    · exact mem_range.mpr (by have := mem_range.mp h;change x<j-1 at this;change x<w+j;omega)
  · rw [card_union_of_disjoint disj,base]
    change p-1+(range (j-1)).card=p+j-2
    rw [card_range];omega
  · intro e cop a span
    obtain ⟨i,hi,hit⟩:=coprime_grid (N:=w+j) (by omega : 0<p) (le_refl p) label cop a span
    exact ⟨i,hi,mem_union_left _ hit⟩
  · have eq : leftF j (B∪extra)=extra := by
      ext x
      simp only [leftF,mem_filter,mem_union]
      constructor
      · rintro ⟨ha,lo⟩
        rcases ha with h|h
        · have := (boundary h).1;omega
        · exact h
      · intro h
        exact ⟨Or.inr h,by have h':=mem_range.mp h;change x<j-1 at h';omega⟩
    rw [eq];exact card_range _
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h,lo⟩:=mem_filter.mp hx
    change w≤x at lo
    rcases mem_union.mp h with h|h
    · have := (boundary h).2;omega
    · have h':=mem_range.mp h;change x<j-1 at h';omega

#print axioms sharp_fringe_allowance
end Erdos142StepFringes
