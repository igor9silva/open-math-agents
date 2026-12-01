import VariableBlocks

/-! Any fixed finite list of four-term-free patterns occurs simultaneously
with at least a constant multiple of the extremal size in large intervals. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0

def containsShift (D P : Finset ℕ) := ∃ a : ℕ, ∀ j∈P,a+j∈D

private theorem empty_free : Free ∅ := by intro a d pos hit; simpa using hit.1
private theorem pair_free (q : ℕ) : Free {0,q} := by
  intro a d pos hit
  simp only [mem_insert,mem_singleton] at hit
  omega

/-- Translate finitely many admissible patterns into a single admissible template. -/
theorem one_template (patterns : List (Finset ℕ)) (good : ∀ P∈patterns,Free P) :
    ∃ D : Finset ℕ, Free D ∧ ∀ P∈patterns, containsShift D P := by
  induction patterns with
  | nil => exact ⟨∅,empty_free,by simp⟩
  | cons P rest ih =>
    obtain ⟨D,safe,prior⟩ := ih (fun Q h => good Q (List.mem_cons_of_mem _ h))
    let L := max (P.sup id) (D.sup id)
    let q := 2*L+1
    let T : Finset ℕ := {0,q}
    let pieces := fun t : ℕ => if t=0 then P else D
    have nz : q≠0 := by dsimp [q];omega
    have fill : Free (blocks T pieces) := by
      apply free_blocks (q:=q) (r:=0) (L:=L) (by dsimp [q];omega) (pair_free q)
      · intro t h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl <;> simp
      · intro t _
        dsimp [pieces]
        split
        · exact good P (List.mem_cons_self ..)
        · exact safe
      · intro t _ j hj
        dsimp [pieces] at hj
        split at hj
        · exact (le_sup (f:=id) hj).trans (le_max_left _ _)
        · exact (le_sup (f:=id) hj).trans (le_max_right _ _)
    refine ⟨blocks T pieces,fill,?_⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl|old
    · refine ⟨0,fun j hj => mem_blocks.mpr ⟨0,by simp [T],j,by simpa [pieces] using hj,rfl⟩⟩
    · obtain ⟨a,emb⟩ := prior Q old
      refine ⟨q+a,fun j hj => mem_blocks.mpr ⟨q,by simp [T],a+j,?_,by omega⟩⟩
      simpa [pieces,nz] using emb j hj

private theorem densest (S : Finset ℕ) (q : ℕ) (pos : 0<q) :
    ∃ r : ℕ, S.card ≤ q * (S.filter fun x => x%q=r).card := by
  let f := fun r => (S.filter fun x => x%q=r).card
  obtain ⟨r,rr,eq⟩ := exists_mem_eq_sup (range q) ⟨0,mem_range.mpr pos⟩ f
  have partition := @card_eq_sum_card_fiberwise _ _ _ (fun x : ℕ => x%q) S (range q)
    (by intro x hx; exact mem_range.mpr (Nat.mod_lt _ pos))
  have cap : ∑ i∈range q,f i ≤ ∑ _i∈range q,f r := by
    apply sum_le_sum
    intro i hi
    exact (le_sup (f:=f) hi).trans_eq eq
  refine ⟨r,?_⟩
  rw [partition]
  simpa [f] using cap

/-- The factor and boundary loss are explicit in the diameter of the template. -/
theorem frequent_template (D : Finset ℕ) (safeD : Free D) {L : ℕ} (width : ∀ j∈D,j≤L)
    {A : Finset ℕ} {N : ℕ} (bound : A ⊆ Icc 1 N) (safeA : Free A) :
    ∃ B T : Finset ℕ, B⊆Icc 1 N ∧ Free B ∧ A.card ≤ (2*L+1)*T.card+L ∧
      ∀ t∈T, ∀ j∈D,t+j∈B := by
  let q := 2*L+1
  let core := A.filter fun x => x+L≤N
  have trim : A.card ≤ core.card+L := by
    have sub : A\core ⊆ Icc (N-L+1) N := by
      intro x hx
      obtain ⟨mem,excluded⟩ := mem_sdiff.mp hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp (bound mem)
      have cut : ¬x+L≤N := fun h => excluded (mem_filter.mpr ⟨mem,h⟩)
      exact mem_Icc.mpr ⟨by omega,hi⟩
    have cap := card_le_card sub
    rw [Nat.card_Icc] at cap
    have := card_sdiff_add_card_eq_card (show core⊆A from filter_subset _ _)
    omega
  obtain ⟨r,population⟩ := densest core q (by dsimp [q];omega)
  let T := core.filter fun x => x%q=r
  have sub : T⊆A := (filter_subset _ _).trans (filter_subset _ _)
  have safeT : Free T := fun a d pos hit => safeA a d pos ⟨sub hit.1,sub hit.2.1,sub hit.2.2.1,sub hit.2.2.2⟩
  let B := blocks T fun _ => D
  refine ⟨B,T,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨t,ht,j,hj,rfl⟩ := mem_blocks.mp hy
    have lo := (mem_Icc.mp (bound (sub ht))).1
    have hi := (mem_filter.mp (mem_filter.mp ht).1).2
    have := width j hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · exact free_blocks (q:=q) (r:=r) (L:=L) (by dsimp [q];omega) safeT
      (fun _ hx => (mem_filter.mp hx).2) (fun _ _ => safeD) (fun _ _ => width)
  · change A.card ≤ q*(core.filter fun x => x%q=r).card+L
    omega
  · intro t ht j hj; exact mem_blocks.mpr ⟨t,ht,j,hj,rfl⟩

theorem simultaneous (patterns : List (Finset ℕ)) (good : ∀ P∈patterns,Free P) :
    ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A⊆Icc 1 N → Free A →
      ∃ B : Finset ℕ, B⊆Icc 1 N ∧ Free B ∧
        ∀ P∈patterns, ∃ starts : Finset ℕ, A.card ≤ (2*L+1)*starts.card+L ∧
          ∀ x∈starts, ∀ i∈P, x+i∈B := by
  obtain ⟨D,safe,hosts⟩ := one_template patterns good
  refine ⟨D.sup id,?_⟩
  intro N A bound free
  obtain ⟨B,T,location,freeB,count,copy⟩ := frequent_template D safe
    (fun j hj => le_sup (f:=id) hj) bound free
  refine ⟨B,location,freeB,?_⟩
  intro P hp
  obtain ⟨a,inside⟩ := hosts P hp
  refine ⟨T.image (fun t => t+a),?_,?_⟩
  · simpa only [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)] using count
  · intro x hx i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    simpa [Nat.add_assoc] using copy t ht (a+i) (inside i hi)

#print axioms one_template
#print axioms frequent_template
#print axioms simultaneous
end ParallelTriples.Patterns
