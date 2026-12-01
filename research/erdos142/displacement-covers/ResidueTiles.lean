import DifferenceBasis
import FixedDisplacements

/-! Lift six-site patterns modulo 31 over a ternary difference basis. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def digitStep (c : Fin 16) : ℕ := if c.val∈({1,2,4,15} : Finset ℕ) then 3
  else if c.val∈({3,14} : Finset ℕ) then 4 else 1

def digits (c : Fin 16) := six (digitStep c) c.val

theorem digit_data : ∀ c : Fin 16, digitStep c∈({1,3,4} : Finset ℕ) ∧
    ∀ j∈digits c, j<31 := by decide +kernel

theorem digit_safe : ∀ (c : Fin 16) (a h : Fin 31),
    (∀ i : Fin 4, (a.val+i.val*h.val)%31 ∈ digits c) → h.val=0 := by decide +kernel

def tile (C : Finset ℕ) (c : Fin 16) := (C ×ˢ digits c).image fun t => 31*t.1+t.2

private theorem index_of {C : Finset ℕ} {c : Fin 16} {x : ℕ} (hx : x∈tile C c) :
    x/31∈C ∧ x%31∈digits c := by
  obtain ⟨⟨a,j⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨ca,dj⟩ := mem_product.mp hp
  have short := (digit_data c).2 j dj
  exact ⟨by convert ca using 1; omega,by convert dj using 1; omega⟩

theorem tile_free {C : Finset ℕ} (safe : Free C) (c : Fin 16) : Free (tile C c) := by
  intro a d pos hits
  obtain ⟨a0,j0⟩ := index_of hits.1
  obtain ⟨a1,j1⟩ := index_of hits.2.1
  obtain ⟨a2,j2⟩ := index_of hits.2.2.1
  obtain ⟨a3,j3⟩ := index_of hits.2.2.2
  have residue := digit_safe c ⟨a%31,by omega⟩ ⟨d%31,by omega⟩ (by
    intro i
    fin_cases i
    · simpa using j0
    · convert j1 using 1; dsimp; omega
    · convert j2 using 1; dsimp; omega
    · convert j3 using 1; dsimp; omega)
  change d%31=0 at residue
  apply safe (a/31) (d/31) (by omega)
  exact ⟨a0,by convert a1 using 1; omega,by convert a2 using 1; omega,by convert a3 using 1; omega⟩

theorem tile_bound {C : Finset ℕ} {W : ℕ} (width : ∀ a∈C, a≤W) (c : Fin 16)
    {x : ℕ} (hx : x∈tile C c) : x ≤ 31*W+30 := by
  have := width _ (index_of hx).1
  omega

theorem tile_size (C : Finset ℕ) (c : Fin 16) : (tile C c).card ≤ 6*C.card := by
  have small : ∀ i : Fin 16, (digits i).card≤6 := by decide +kernel
  calc
    (tile C c).card ≤ (C ×ˢ digits c).card := card_image_le
    _ = C.card*(digits c).card := card_product _ _
    _ ≤ C.card*6 := Nat.mul_le_mul_left _ (small c)
    _ = 6*C.card := Nat.mul_comm _ _

theorem tile_width {H : ℕ} (C : Basis H) (c : Fin 16) {x : ℕ} (hx : x∈tile C.points c) :
    x ≤ 31*H+30 := by
  have := C.bound _ (index_of hx).1
  omega

def row (A : Finset ℕ) (s x : ℕ) := x∈A ∧ x+s∈A ∧ x+2*s∈A

private theorem rows {C : Finset ℕ} {a : ℕ} (ha : a∈C) (c : Fin 16) :
    row (tile C c) (digitStep c) (31*a) ∧ row (tile C c) (digitStep c) (31*a+c.val) := by
  have put : ∀ j∈digits c, 31*a+j∈tile C c := by
    intro j hj
    exact mem_image.mpr ⟨(a,j),mem_product.mpr ⟨ha,hj⟩,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simpa using put 0 (by simp [digits,six])
  · exact put _ (by simp [digits,six])
  · exact put _ (by simp [digits,six])
  · exact put _ (by simp [digits,six])
  · simpa [Nat.add_assoc] using put (c.val+digitStep c) (by simp [digits,six])
  · simpa [Nat.add_assoc] using put (c.val+2*digitStep c) (by simp [digits,six])

theorem realize_in {C : Finset ℕ} {H : ℕ} (diffs : ∀ h≤H, ∃ a∈C,a+h∈C)
    (d : ℕ) (large : d/31+1 ≤ H) :
    ∃ (c : Fin 16) (x : ℕ), row (tile C c) (digitStep c) x ∧
      row (tile C c) (digitStep c) (x+d) := by
  by_cases left : d%31≤15
  · let c : Fin 16 := ⟨d%31,by omega⟩
    obtain ⟨a,ha,hb⟩ := diffs (d/31) (by omega)
    refine ⟨c,31*a,(rows ha c).1,?_⟩
    convert (rows hb c).2 using 1; dsimp [c]; omega
  · let c : Fin 16 := ⟨31-d%31,by omega⟩
    obtain ⟨a,ha,hb⟩ := diffs (d/31+1) large
    refine ⟨c,31*a+c.val,(rows ha c).2,?_⟩
    convert (rows hb c).1 using 1; dsimp [c]; omega

theorem realize {H : ℕ} (C : Basis H) (d : ℕ) (large : d/31+1 ≤ H) :
    ∃ (c : Fin 16) (x : ℕ), row (tile C.points c) (digitStep c) x ∧
      row (tile C.points c) (digitStep c) (x+d) :=
  realize_in C.diffs d large

#print axioms digit_safe
#print axioms tile_free
#print axioms realize
end ParallelTriples.Patterns
