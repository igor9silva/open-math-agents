import EightColoring

namespace ParallelTriples.CyclicEight
open Finset ParallelTriples101 ParallelTriples.CyclicNine
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0

private theorem unit_norm (A : Finset G) (many : 8 ≤ (starts A 1).card) :
    ∃ t : G, DenseEight (pull A 1 t) := by
  let T := (starts A 1).image (fun x : G => x.val)
  have size : T.card=(starts A 1).card := card_image_of_injective _ (ZMod.val_injective 101)
  have bounded : T ⊆ range 101 := by
    intro j hj
    obtain ⟨x,_mem,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr x.val_lt
  have membership (j : ℕ) : j%101 ∈ T ↔ fits A j := by
    constructor
    · intro mem
      obtain ⟨x,hx,eq⟩ := mem_image.mp mem
      have ex : x=(j:G) := (ZMod.val_injective 101) (by rwa [ZMod.val_natCast])
      subst x
      simpa [fits,starts] using hx
    · intro h
      exact mem_image.mpr ⟨(j:G),by simpa [fits,starts] using h,ZMod.val_natCast 101 j⟩
  obtain ⟨t,ht,valid⟩ := ParallelTriples.CyclicWindows.dense_prefixes 101 8 (by decide) T bounded (size ▸ many)
  refine ⟨(t:G),?_⟩
  intro w hw
  have equal : ((range w).filter fun j => (t+j)%101 ∈ T) = localStarts (pull A 1 (t:G)) w := by
    ext x
    simp only [localStarts,mem_filter,membership,fits,mem_pull,Nat.cast_add,one_mul]
    ring_nf
  rw [←equal]
  exact valid w hw

private theorem at_zero {A : Finset G} (dense : DenseEight A) : Inside 7 A := by
  have hit : fits A 0 := by
    by_contra missing
    have small : localStarts A 1 = ∅ := by simp [localStarts,missing]
    have := dense 1 (by decide)
    simp [small] at this
  exact enlarge (w:=0) (by intro j hj; simp at hj) hit

theorem at_most_twenty_nine_with (cert : Required 7 0 0) {A : Finset G} (safe : Free A)
    {s : G} (step : s≠0) (eight : 8 ≤ (starts A s).card) : A.card ≤ 29 := by
  by_contra! many
  let B := pull A s 0
  have safeB : Free B := free_pull safe step 0
  have countB : (starts B 1).card=(starts A s).card := by simp [B,starts_pull,card_pull _ step]
  obtain ⟨t,dense⟩ := unit_norm B (countB ▸ eight)
  let C := pull B 1 t
  have one : (1:G)≠0 := by decide
  have safeC : Free C := free_pull safeB one t
  have size : C.card=A.card := by simp [C,B,card_pull _ step,card_pull _ one]
  exact cert C safeC dense (by omega) (at_zero dense)
    (by intro j hj; simp at hj) (by intro j hj; simp at hj)

#print axioms at_most_twenty_nine_with
end ParallelTriples.CyclicEight
