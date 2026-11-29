import PesosDeHipergrafos

/-! Antichain, monotonicity, and independence assertions in Lemmas 3.2--3.5
of Campos and Samotij, https://arxiv.org/html/2408.06617v2#S3.SS2 . -/
namespace CamposSamotij
open Finset
set_option maxHeartbeats 1200000

noncomputable def retained (H F : Graph) : Graph := by
  classical exact H.filter (fun E => ¬HasEdge F E)

noncomputable def update (H F : Graph) : Graph := retained H F ∪ F

noncomputable def upset (V : Edge) (H : Graph) : Graph := by
  classical exact V.powerset.filter (HasEdge H)

noncomputable def remaining (V : Edge) (H : Graph) := V.powerset.card-(upset V H).card

@[simp] theorem mem_retained {H F : Graph} {E : Edge} :
    E ∈ retained H F ↔ E∈H ∧ ¬HasEdge F E := by classical simp [retained]

@[simp] theorem mem_update {H F : Graph} {E : Edge} :
    E ∈ update H F ↔ (E∈H ∧ ¬HasEdge F E) ∨ E∈F := by classical simp [update]

@[simp] theorem mem_upset {V E : Edge} {H : Graph} :
    E ∈ upset V H ↔ E ⊆ V ∧ HasEdge H E := by classical simp [upset]

theorem update_covers (H F : Graph) {A : Edge} (h : HasEdge H A) : HasEdge (update H F) A := by
  classical
  obtain ⟨E,hE,sub⟩ := h
  by_cases inc : HasEdge F E
  · obtain ⟨Y,hY,inside⟩ := inc
    exact ⟨Y,mem_update.mpr (Or.inr hY),inside.trans sub⟩
  · exact ⟨E,mem_update.mpr (Or.inl ⟨hE,inc⟩),sub⟩

structure Base (V : Edge) (r : ℕ) (H : Graph) : Prop where
  onV : On V H
  sizes : ∀ E ∈ H, 1 ≤ E.card ∧ E.card ≤ r
  antichain : Sperner H

/-- Every introduced edge is a proper subset of an old edge. -/
structure Replacement (H F : Graph) (u : ℕ) : Prop where
  nonempty : F.Nonempty
  uniform : Uniform u F
  proper : ∀ Y ∈ F, ∃ E ∈ H, Y ⊆ E ∧ Y.card < E.card

theorem Replacement.fresh {V : Edge} {r u : ℕ} {H F : Graph} (base : Base V r H)
    (rep : Replacement H F u) {Y : Edge} (hy : Y ∈ F) : ¬ HasEdge H Y := by
  obtain ⟨E,hE,sub,strict⟩ := rep.proper Y hy
  rintro ⟨A,hA,inc⟩
  have eq := base.antichain A hA E hE (inc.trans sub)
  have le := card_le_card inc
  rw [eq] at le
  omega

theorem update_base {V : Edge} {r u : ℕ} {H F : Graph} (base : Base V r H)
    (rep : Replacement H F u) (up : 0 < u) (ur : u ≤ r) : Base V r (update H F) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro E he
    rcases mem_update.mp he with h|h
    · exact base.onV _ h.1
    · obtain ⟨A,ha,inc,_⟩ := rep.proper E h
      exact inc.trans (base.onV _ ha)
  · intro E he
    rcases mem_update.mp he with h|h
    · exact base.sizes _ h.1
    · rw [rep.uniform _ h]; exact ⟨up,ur⟩
  · intro E he A ha sub
    rcases mem_update.mp he with ⟨hE,nE⟩|hE <;> rcases mem_update.mp ha with ⟨hA,nA⟩|hA
    · exact base.antichain _ hE _ hA sub
    · exact False.elim (rep.fresh base hA ⟨E,hE,sub⟩)
    · exact False.elim (nA ⟨E,hE,sub⟩)
    · exact uniform_sperner rep.uniform _ hE _ hA sub

theorem remaining_decreases {V : Edge} {r u : ℕ} {H F : Graph} (base : Base V r H)
    (rep : Replacement H F u) : remaining V (update H F)<remaining V H := by
  classical
  have inc : upset V H ⊆ upset V (update H F) := by
    intro E he
    exact mem_upset.mpr ⟨(mem_upset.mp he).1,update_covers H F (mem_upset.mp he).2⟩
  obtain ⟨Y,hy⟩ := rep.nonempty
  obtain ⟨E,he,sub,_⟩ := rep.proper Y hy
  have yes : Y ∈ upset V (update H F) := mem_upset.mpr
    ⟨sub.trans (base.onV _ he),Y,mem_update.mpr (Or.inr hy),Subset.rfl⟩
  have no : Y ∉ upset V H := fun h => rep.fresh base hy (mem_upset.mp h).2
  have strict := card_lt_card ((ssubset_iff_of_subset inc).mpr ⟨Y,yes,no⟩)
  have cap := card_le_card (filter_subset (HasEdge (update H F)) V.powerset)
  change (upset V (update H F)).card ≤ V.powerset.card at cap
  unfold remaining
  omega

theorem independent_update {H F : Graph} {I : Edge} (h : Independent H I)
    (f : Independent F I) : Independent (update H F) I := by
  intro E he
  rcases mem_update.mp he with old|new
  · exact h E old.1
  · exact f E new

theorem independent_links {H : Graph} {I L : Edge} (s : ℕ) (h : Independent H I)
    (inc : L ⊆ I) : Independent (links H s L) I := by
  intro Y hy sub
  obtain ⟨E,he,rfl⟩ := mem_image.mp hy
  obtain ⟨hE,_,subL⟩ := mem_star.mp he
  apply h E hE
  simpa only [sdiff_union_of_subset subL] using union_subset sub inc

theorem independent_reject {L I : Edge} (h : ¬ L ⊆ I) : Independent {L} I := by
  intro E hE
  simpa only [mem_singleton.mp hE] using h

#print axioms update_base
#print axioms remaining_decreases
end CamposSamotij
