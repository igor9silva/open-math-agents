import LinearHost

namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The construction uses at most 96 sites per site of any supplied free difference basis. -/
theorem sparse_host {C : Finset ℕ} {K W : ℕ} (safe : Free C) (width : ∀ a∈C,a≤W)
    (covers : ∀ h≤K, ∃ a∈C,a+h∈C) :
    ∃ B : Finset ℕ, Free B ∧ B.card≤96*C.card ∧ (∀ j∈B, j≤2511*W+2470) ∧
      ∀ d : ℕ, d/31+1≤K → ∃ s∈({1,3,4} : Finset ℕ), ∃ x, row B s x ∧ row B s (x+d) := by
  classical
  let f := fun i : ℕ => tile C (⟨i%16,by omega⟩ : Fin 16)
  obtain ⟨D,freeD,short,host⟩ := pack (31*W+30) 4 f (fun _ _ => tile_free safe _)
    (fun _ _ _ hj => tile_bound width _ hj)
  have copies (c : Fin 16) : containsShift D (tile C c) := by
    have g := host c.val (show c.val<16 from c.isLt)
    have eq : (⟨c.val%16,by omega⟩ : Fin 16)=c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    dsimp [f] at g; rwa [eq] at g
  choose a ha using copies
  let part := fun c : Fin 16 => (tile C c).image fun t => a c+t
  let B := univ.biUnion part
  have sub : B⊆D := by
    intro j hj
    obtain ⟨c,_,item⟩ := mem_biUnion.mp hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp item
    exact ha c t ht
  have add (c : Fin 16) : ∀ t∈tile C c,a c+t∈B := fun t ht =>
    mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨t,ht,rfl⟩⟩
  refine ⟨B,?_,?_,?_,?_⟩
  · intro j h pos hits
    exact freeD j h pos ⟨sub hits.1,sub hits.2.1,sub hits.2.2.1,sub hits.2.2.2⟩
  · calc
      B.card ≤ ∑ c : Fin 16,(part c).card := card_biUnion_le
      _ ≤ ∑ _c : Fin 16,6*C.card := sum_le_sum fun c _ => card_image_le.trans (tile_size C c)
      _ = 96*C.card := by simp; omega
  · intro j hj
    have h := short j (sub hj); dsimp [packedWidth] at h;omega
  · intro d hd
    obtain ⟨c,x,rx,ry⟩ := realize_in covers d hd
    refine ⟨digitStep c,(digit_data c).1,a c+x,move (add c) rx,?_⟩
    simpa [Nat.add_assoc] using move (add c) ry
where
  move {D B : Finset ℕ} {a s x : ℕ} (h : ∀ j∈D,a+j∈B) (r : row D s x) : row B s (a+x) :=
    ⟨h _ r.1,by simpa [Nat.add_assoc] using h _ r.2.1,by simpa [Nat.add_assoc] using h _ r.2.2⟩

#print axioms sparse_host
end ParallelTriples.Patterns
