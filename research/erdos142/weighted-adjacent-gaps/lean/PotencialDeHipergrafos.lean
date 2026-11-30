import ControleDeGraus
import PesoDeCoberturas

/-! Charging removed edges to the new ones, the potential argument for
Campos and Samotij, Theorem A. The potential omits the initial top layer. -/
namespace CamposSamotij
open Finset
open scoped BigOperators
set_option maxHeartbeats 1800000

theorem removed_at_one {V : Edge} {r u : ℕ} {p b : ℝ} {H F : Graph}
    (base : Base V r H) (control : Controlled V r p b H) (rep : Replacement H F u)
    (up : 0 < u) (hp : 0 ≤ p) (hb : 0 ≤ b) (budget : 2*(r:ℝ)*b ≤ 1/2)
    {Y : Edge} (hy : Y ∈ F) :
    weight p ((low H r).filter (Y ⊆ ·)) ≤ (1/2:ℝ)*p^Y.card := by
  classical
  have yp : 0 < Y.card := (rep.uniform _ hy).symm ▸ up
  obtain ⟨A,ha,sub,_⟩ := rep.proper Y hy
  have inV := sub.trans (base.onV _ ha)
  have each (t : ℕ) (ht : t∈range r) : weight p (star H t Y) ≤ (2*b)*p^Y.card := by
    by_cases yt : Y.card<t
    · rw [weight_star p H t Y yt.le]
      exact mul_le_mul_of_nonneg_right (control t Y inV yp yt (mem_range.mp ht)) (pow_nonneg hp _)
    · have empty : star H t Y=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro E he
        obtain ⟨hE,size,inc⟩ := mem_star.mp he
        have eq := eq_of_subset_of_card_le inc (by omega)
        exact rep.fresh base hy ⟨E,hE,eq ▸ Subset.rfl⟩
      simp only [empty,weight,sum_empty]
      positivity
  calc
    _ ≤ ∑ t ∈ range r, weight p (star H t Y) := by
      apply weight_by_cover hp
      intro E he
      obtain ⟨hE,inc⟩ := mem_filter.mp he
      obtain ⟨mem,sz⟩ := mem_low.mp hE
      exact ⟨E.card,mem_range.mpr sz,mem_star.mpr ⟨mem,rfl,inc⟩⟩
    _ ≤ ∑ _t ∈ range r, (2*b)*p^Y.card := sum_le_sum each
    _ = (2*(r:ℝ)*b)*p^Y.card := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right budget (pow_nonneg hp _)

noncomputable def removed (H F : Graph) (r : ℕ) : Graph := by
  classical exact (low H r).filter (HasEdge F)

theorem removed_weight {V : Edge} {r u : ℕ} {p b : ℝ} {H F : Graph}
    (base : Base V r H) (control : Controlled V r p b H) (rep : Replacement H F u)
    (up : 0 < u) (hp : 0 ≤ p) (hb : 0 ≤ b) (budget : 2*(r:ℝ)*b ≤ 1/2) :
    weight p (removed H F r) ≤ (1/2:ℝ)*weight p F := by
  classical
  calc
    _ ≤ ∑ Y ∈ F, weight p ((low H r).filter (Y ⊆ ·)) := by
      apply weight_by_cover hp
      intro E he
      obtain ⟨hl,h⟩ := mem_filter.mp he
      obtain ⟨Y,hy,inc⟩ := h
      exact ⟨Y,hy,mem_filter.mpr ⟨hl,inc⟩⟩
    _ ≤ ∑ Y ∈ F, (1/2:ℝ)*p^Y.card := by
      apply sum_le_sum
      exact fun _ hy => removed_at_one base control rep up hp hb budget hy
    _ = _ := by simp only [weight,mul_sum]

theorem potential_increase {V : Edge} {r u : ℕ} {p b : ℝ} {H F : Graph}
    (base : Base V r H) (control : Controlled V r p b H) (rep : Replacement H F u)
    (up : 0 < u) (ur : u < r) (hp : 0 ≤ p) (hb : 0 ≤ b) (budget : 2*(r:ℝ)*b ≤ 1/2) :
    weight p (low H r)+(1/2:ℝ)*weight p F ≤ weight p (low (update H F) r) := by
  classical
  let R := low (retained H F) r
  let D := removed H F r
  have splitOld : R∪D=low H r := by
    ext E
    simp only [R,D,removed,mem_union,mem_low,mem_filter,mem_retained]
    tauto
  have splitNew : R∪F=low (update H F) r := by
    ext E
    simp only [R,mem_union,mem_low,mem_retained,mem_update]
    constructor
    · rintro (old|new)
      · exact ⟨Or.inl old.1,old.2⟩
      · exact ⟨Or.inr new,by rw [rep.uniform E new]; exact ur⟩
    · rintro ⟨(old|new),sz⟩
      · exact Or.inl ⟨old,sz⟩
      · exact Or.inr new
  have oldDisj : Disjoint R D := by
    apply disjoint_left.mpr
    intro E he hd
    exact (mem_retained.mp (mem_low.mp he).1).2 (mem_filter.mp hd).2
  have newDisj : Disjoint R F := by
    apply disjoint_left.mpr
    intro E he hf
    exact (mem_retained.mp (mem_low.mp he).1).2 ⟨E,hf,Subset.rfl⟩
  have bound := removed_weight base control rep up hp hb budget
  change weight p D ≤ (1/2:ℝ)*weight p F at bound
  rw [←splitOld,←splitNew,weight_union_disjoint p oldDisj,weight_union_disjoint p newDisj]
  linarith

#print axioms potential_increase
end CamposSamotij
