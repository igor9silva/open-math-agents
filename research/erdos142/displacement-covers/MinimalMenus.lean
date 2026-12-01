import MenuTable

namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns ParallelTriples.TwoRows
set_option maxHeartbeats 2000000
/-- The five possible triples, up to multiplication by a positive integer. -/
def tripleMenu (S : Finset ℕ) : Prop := ∃ k : ℕ, 0 < k ∧
  ((2*k ∈ S ∧ 3*k ∈ S ∧ 8*k ∈ S) ∨ (k ∈ S ∧ 3*k ∈ S ∧ 4*k ∈ S) ∨
   (k ∈ S ∧ 3*k ∈ S ∧ 8*k ∈ S) ∨ (k ∈ S ∧ 4*k ∈ S ∧ 6*k ∈ S) ∨
   (k ∈ S ∧ 6*k ∈ S ∧ 8*k ∈ S))

private theorem transfer_listed {S V : Finset ℕ} {a : ℕ} (h : listed V)
    (a0 : 0<a) (base : a ∈ S) (index : ∀ i ∈ V, ∃ s ∈ S, a*i=6*s) : tripleMenu S := by
  rcases h with q|q|q|q|q
  all_goals obtain ⟨x, hx, ex⟩ := index _ q.1
  all_goals obtain ⟨z, hz, ez⟩ := index _ q.2
  · refine ⟨a/2, by omega, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rwa [show 2*(a/2)=a by omega]
    · rwa [show 3*(a/2)=x by omega]
    · rwa [show 8*(a/2)=z by omega]
  · exact ⟨a,a0,Or.inr (Or.inl ⟨base,by rwa [show 3*a=x by omega],by rwa [show 4*a=z by omega]⟩)⟩
  · exact ⟨a,a0,Or.inr (Or.inr (Or.inl ⟨base,by rwa [show 3*a=x by omega],by rwa [show 8*a=z by omega]⟩))⟩
  · exact ⟨a,a0,Or.inr (Or.inr (Or.inr (Or.inl ⟨base,by rwa [show 4*a=x by omega],by rwa [show 6*a=z by omega]⟩)))⟩
  · exact ⟨a,a0,Or.inr (Or.inr (Or.inr (Or.inr ⟨base,by rwa [show 6*a=x by omega],by rwa [show 8*a=z by omega]⟩)))⟩

theorem classify {S : Finset ℕ} (pos : ∀ s ∈ S, 0 < s) :
    legal S ↔ (∃ a ∈ S, ∃ b ∈ S, Disjoint (marks a) (marks b)) ∨ tripleMenu S := by
  classical
  constructor
  · intro good
    by_cases pair : ∃ a ∈ S, ∃ b ∈ S, Disjoint (marks a) (marks b)
    · exact Or.inl pair
    right
    have meet (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) :
        ∃ y ∈ marks a, y ∈ marks b := by
      by_contra! separated
      exact pair ⟨a, ha, b, hb, disjoint_left.mpr separated⟩
    obtain ⟨u, hu, _⟩ := good 1 (by decide)
    let a := S.min' ⟨u,hu⟩
    have ha : a ∈ S := S.min'_mem _
    have a0 := pos a ha
    let V := candidates.filter fun i => ∃ s ∈ S, a*i=6*s
    have index (i : ℕ) (hi : i ∈ V) : ∃ s ∈ S, a*i=6*s := (mem_filter.mp hi).2
    have repr (s : ℕ) (hs : s ∈ S) : ∃ i ∈ V, a*i=6*s := by
      obtain ⟨y, hy, hy'⟩ := meet a ha s hs
      obtain ⟨i, hi, eq⟩ := normalize (S.min'_le s hs) a0 hy hy'
      exact ⟨i, mem_filter.mpr ⟨hi,s,hs,eq⟩,eq⟩
    rcases alternatives V (mem_powerset.mpr (filter_subset _ _)) with bad|types|common
    · obtain ⟨i, hi, j, hj, dis⟩ := bad
      obtain ⟨s, hs, ei⟩ := index i hi
      obtain ⟨t, ht, ej⟩ := index j hj
      obtain ⟨y, ys, yt⟩ := meet s hs t ht
      obtain ⟨c, hc, eq⟩ := mem_image.mp ys
      have yi : c*i ∈ marks i := mem_image.mpr ⟨c,hc,rfl⟩
      exfalso
      apply disjoint_left.mp dis yi
      apply (scale_marks a0).mp
      rw [ej, mul_left_comm, ei, mul_left_comm c 6, eq]
      exact (scale_marks (by decide : 0<6)).mpr yt
    · exact transfer_listed types a0 ha index
    · obtain ⟨y, hy6, hy⟩ := common
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hy6
      have c0 : 0<c := by simp [factors] at hc; omega
      exfalso
      apply (legal_iff_no_common pos).mp good
      refine ⟨a*c, Nat.mul_pos a0 c0, ?_⟩
      intro s hs
      obtain ⟨i, hi, eq⟩ := repr s hs
      have h := (scale_marks a0).mpr (hy i hi)
      rw [eq, show a*(c*6) = 6*(a*c) by ring] at h
      exact (scale_marks (by decide : 0<6)).mp h
  · intro h
    apply (legal_iff_no_common pos).mpr
    rintro ⟨y, _, common⟩
    rcases h with ⟨a,ha,b,hb,dis⟩|⟨k,hk,patterns⟩
    · exact disjoint_left.mp dis (common _ ha) (common _ hb)
    · rcases patterns with h|h|h|h|h
      all_goals
        have h1 := mem_marks.mp (common _ h.1)
        have h2 := mem_marks.mp (common _ h.2.1)
        have h3 := mem_marks.mp (common _ h.2.2)
        omega

#print axioms legal_iff_no_common
#print axioms classify
end ParallelTriples.Menus
