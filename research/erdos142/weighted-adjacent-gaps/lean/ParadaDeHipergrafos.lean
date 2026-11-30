import ConsultasDeHipergrafos
import PesoDeCoberturas

/-! The stopping bounds for Campos and Samotij, including empty vertex sets.
The absence of a heavy link forces a cheap cover on the eligible vertices. -/
namespace CamposSamotij
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

def eligible (V : Edge) (H : Graph) : Edge := V.filter (fun v => {v} ∉ H)
def largeEdges (H : Graph) : Graph := H.filter (fun E => 2 ≤ E.card)

theorem large_inside {V : Edge} {r : ℕ} {H : Graph} (base : Base V r H)
    {E : Edge} (he : E ∈ largeEdges H) : E ⊆ eligible V H := by
  obtain ⟨hE,sz⟩ := mem_filter.mp he
  intro v hv
  refine mem_filter.mpr ⟨base.onV E hE hv,?_⟩
  intro single
  have eq := base.antichain {v} single E hE (singleton_subset_iff.mpr hv)
  rw [←eq,card_singleton] at sz
  omega

theorem independent_eligible {V I : Edge} {H : Graph} (inside : I ⊆ V)
    (free : Independent H I) : I ⊆ eligible V H := by
  intro v hv
  exact mem_filter.mpr ⟨inside hv,fun h => free {v} h (singleton_subset_iff.mpr hv)⟩

theorem no_heavy_cost {V : Edge} {r : ℕ} {p b : ℝ} {H : Graph} (base : Base V r H)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (budget : (r:ℝ)*b ≤ 1)
    (stop : ¬∃ s L, Heavy V r p b H s L) :
    weight p (largeEdges H) ≤ p*((eligible V H).card:ℝ) := by
  classical
  let C := eligible V H
  let T := C ×ˢ Icc 2 r
  let F (z : ℕ×ℕ) := star H z.2 {z.1}
  have covers (E : Edge) (he : E ∈ largeEdges H) : ∃ z ∈ T, E ∈ F z := by
    obtain ⟨hE,sz⟩ := mem_filter.mp he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by omega)
    exact ⟨(v,E.card),mem_product.mpr ⟨large_inside base he hv,mem_Icc.mpr ⟨sz,(base.sizes _ hE).2⟩⟩,
      mem_star.mpr ⟨hE,rfl,singleton_subset_iff.mpr hv⟩⟩
  have each (z : ℕ×ℕ) (hz : z∈T) : weight p (F z) ≤ b*p := by
    obtain ⟨hv,hs⟩ := mem_product.mp hz
    obtain ⟨two,ub⟩ := mem_Icc.mp hs
    have small : score p H z.2 {z.1} < b := by
      by_contra! h
      exact stop ⟨z.2,{z.1},singleton_subset_iff.mpr (mem_filter.mp hv).1,by simp,
        by simp only [card_singleton]; omega,ub,h⟩
    dsimp only [F]
    rw [weight_star _ _ _ _ (by simp; omega),card_singleton,pow_one]
    exact mul_le_mul_of_nonneg_right small.le hp
  have sz : ((Icc 2 r).card:ℝ) ≤ r := by
    exact_mod_cast (show (Icc 2 r).card ≤ r by simp)
  have factor : ((Icc 2 r).card:ℝ)*b ≤ 1 := (mul_le_mul_of_nonneg_right sz hb).trans budget
  calc
    _ ≤ ∑ z ∈ T, weight p (F z) := weight_by_cover hp _ _ _ covers
    _ ≤ ∑ _z ∈ T, b*p := sum_le_sum each
    _ = ((Icc 2 r).card*b)*(p*(C.card:ℝ)) := by simp [T,card_product] <;> ring
    _ ≤ 1*(p*(C.card:ℝ)) := mul_le_mul_of_nonneg_right factor (by positivity)
    _ = _ := one_mul _

theorem terminal_cheap {V : Edge} {r : ℕ} {p : ℝ} {H : Graph} (base : Base V r H)
    (cost : weight p (largeEdges H) ≤ p*((eligible V H).card:ℝ)) :
    CoveredCheaply H p (eligible V H) := by
  refine ⟨largeEdges H,fun E he => ⟨large_inside base he,(mem_filter.mp he).2⟩,?_,cost⟩
  intro A ha sub
  have size := (base.sizes A ha).1
  by_cases two : 2 ≤ A.card
  · exact ⟨A,mem_filter.mpr ⟨ha,two⟩,Subset.rfl⟩
  · obtain ⟨v,rfl⟩ := card_eq_one.mp (show A.card=1 by omega)
    exact False.elim ((mem_filter.mp (sub (mem_singleton_self v))).2 ha)

theorem terminal_total {V : Edge} {r : ℕ} {p : ℝ} {H : Graph} (base : Base V r H)
    (hp : 0 ≤ p) (cost : weight p (largeEdges H) ≤ p*((eligible V H).card:ℝ)) :
    weight p (low H r) ≤ p*(V.card:ℝ) := by
  classical
  let C := eligible V H
  have sub : C ⊆ V := filter_subset _ _
  have sing : layer H 1 ⊆ (V\C).image (fun v => ({v}:Edge)) := by
    intro E he
    obtain ⟨hE,size⟩ := mem_layer.mp he
    obtain ⟨v,rfl⟩ := card_eq_one.mp size
    exact mem_image.mpr ⟨v,mem_sdiff.mpr ⟨base.onV _ hE (mem_singleton_self v),
      fun hv => (mem_filter.mp hv).2 hE⟩,rfl⟩
  have cnt : ((layer H 1).card:ℝ) ≤ (V.card:ℝ)-(C.card:ℝ) := by
    have le := (card_le_card sing).trans card_image_le
    rw [card_sdiff_of_subset sub] at le
    rw [←Nat.cast_sub (R:=ℝ) (card_le_card sub)]
    exact_mod_cast le
  have splitH : layer H 1 ∪ largeEdges H = H := by
    ext E
    simp only [mem_union,mem_layer,largeEdges,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro he
      have sz := (base.sizes _ he).1
      by_cases one : E.card=1
      · exact Or.inl ⟨he,one⟩
      · exact Or.inr ⟨he,by omega⟩
  have disj : Disjoint (layer H 1) (largeEdges H) := by
    apply disjoint_left.mpr
    intro E he hE
    have := (mem_layer.mp he).2
    have two := (mem_filter.mp hE).2
    omega
  apply (weight_mono hp (filter_subset (fun E : Edge => E.card<r) H)).trans
  change weight p H ≤ _
  rw [←splitH,weight_union_disjoint p disj,
      weight_uniform p (fun E he => (mem_layer.mp he).2),pow_one]
  change weight p (largeEdges H) ≤ p*(C.card:ℝ) at cost
  nlinarith only [cost,mul_le_mul_of_nonneg_right cnt hp]

#print axioms no_heavy_cost
#print axioms terminal_total
end CamposSamotij
