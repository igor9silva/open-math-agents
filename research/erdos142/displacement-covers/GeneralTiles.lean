import LinearHost

/-! Copies of an arbitrary admissible six-point digit at a separated integer
scale. The estimates are uniform in the size of the difference basis. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns ParallelTriples.Comparison

private theorem dilate_free {b : ℕ} (bp : 0 < b) {C : Finset ℕ} (safe : Free C) :
    Free (C.image (b*·)) := by
  intro x d dp hit
  obtain ⟨u, hu, eu⟩ := mem_image.mp hit.1
  obtain ⟨v, hv, ev⟩ := mem_image.mp hit.2.1
  obtain ⟨w, hw, ew⟩ := mem_image.mp hit.2.2.1
  obtain ⟨z, hz, ez⟩ := mem_image.mp hit.2.2.2
  have eq1 : u+w = 2*v := Nat.eq_of_mul_eq_mul_left bp (by rw [Nat.mul_add, mul_left_comm b 2]; omega)
  have eq2 : v+z = 2*w := Nat.eq_of_mul_eq_mul_left bp (by rw [Nat.mul_add, mul_left_comm b 2]; omega)
  have lt : u<v := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    omega
  apply safe u (v-u) (by omega)
  exact ⟨hu, by convert hv using 1; omega, by convert hw using 1; omega,
    by convert hz using 1; omega⟩

private theorem six_width {j s c : ℕ} (hj : j ∈ six s c) : j ≤ c+2*s := by
  simp [six] at hj
  omega

private theorem six_size (s c : ℕ) : (six s c).card ≤ 6 := by
  simpa [six] using (List.toFinset_card_le (l := [0,s,2*s,c,c+s,c+2*s]))

def piece (C : Finset ℕ) (b s c : ℕ) := blocks (C.image (b*·)) (fun _ => six s c)

theorem piece_free {C : Finset ℕ} {b s c : ℕ} (carry : 2*(c+2*s)<b)
    (base : Free C) (digit : Free (six s c)) : Free (piece C b s c) := by
  apply free_blocks (q := b) (r := 0) (L := c+2*s) carry (dilate_free (by omega) base)
  · intro t ht
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht
    simp
  · exact fun _ _ => digit
  · exact fun _ _ _ hj => six_width hj

theorem piece_size (C : Finset ℕ) (b s c : ℕ) : (piece C b s c).card ≤ C.card*6 := by
  let T := C.image (b*·)
  calc
    (piece C b s c).card ≤ ∑ t ∈ T, ((six s c).image (fun j => t+j)).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, 6 := sum_le_sum fun _ _ => card_image_le.trans (six_size s c)
    _ = T.card*6 := by simp
    _ ≤ C.card*6 := Nat.mul_le_mul_right _ card_image_le

theorem piece_width {C : Finset ℕ} {b s c W x : ℕ} (bound : ∀ t ∈ C, t ≤ W)
    (hx : x ∈ piece C b s c) : x ≤ b*W+(c+2*s) := by
  obtain ⟨t, ht, j, hj, rfl⟩ := mem_blocks.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (bound _ hu)) (six_width hj)

theorem piece_rows {C : Finset ℕ} {u : ℕ} (hu : u ∈ C) (b s c : ℕ) :
    row (piece C b s c) s (b*u) ∧ row (piece C b s c) s (b*u+c) := by
  have put (j : ℕ) (hj : j ∈ six s c) : b*u+j ∈ piece C b s c :=
    mem_blocks.mpr ⟨b*u, mem_image.mpr ⟨u,hu,rfl⟩,j,hj,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simpa using put 0 (by simp [six])
  · exact put s (by simp [six])
  · exact put (2*s) (by simp [six])
  · exact put c (by simp [six])
  · simpa only [Nat.add_assoc] using put (c+s) (by simp [six])
  · simpa only [Nat.add_assoc] using put (c+2*s) (by simp [six])

#print axioms piece_free
#print axioms piece_size
#print axioms piece_rows
end ParallelTriples.Menus
