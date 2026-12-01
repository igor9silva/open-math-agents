import Mathlib.Tactic

/-! Two integer scales cover all remainders while keeping digits strictly
inside half a period. -/
namespace ParallelTriples.Menus

abbrev TileIndex (m : ℕ) := Fin (3*m+1) × Bool

def stride (m : ℕ) (i : TileIndex m) : ℕ :=
  if i.2 = true ∧ i.1.val ≤ m then 4*m else 8*m

theorem stride_bound (m : ℕ) (i : TileIndex m) : stride m i ≤ 8*m := by
  unfold stride; split <;> omega

theorem stride_carry {s M : ℕ} (limit : s ≤ M) (i : TileIndex (4*(M+1))) :
    2*(i.1.val+2*s) < stride (4*(M+1)) i := by
  have cap := i.1.isLt
  unfold stride
  split <;> omega

theorem two_scales (d m : ℕ) (positive : 0 < m) :
    ∃ i : TileIndex m, ∃ h ≤ d+1, d = stride m i*h+i.1.val ∨ stride m i*h = d+i.1.val := by
  let t := d/(8*m)
  let r := d%(8*m)
  have short : r < 8*m := Nat.mod_lt _ (by omega)
  have eq : 8*m*t+r = d := Nat.div_add_mod _ _
  have small : 2*t ≤ d := (Nat.mul_le_mul_right t (show 2≤8*m by omega)).trans (by omega)
  by_cases first : r ≤ 3*m
  · let i : TileIndex m := (⟨r,by omega⟩,false)
    exact ⟨i,t,by omega,Or.inl (by simpa [i,stride] using eq.symm)⟩
  by_cases last : 5*m ≤ r
  · let i : TileIndex m := (⟨8*m-r,by omega⟩,false)
    refine ⟨i,t+1,by omega,Or.inr ?_⟩
    change 8*m*(t+1) = d+(8*m-r)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have mid : 4*m*(2*t+1) = 8*m*t+4*m := by ring
  by_cases side : 4*m ≤ r
  · let i : TileIndex m := (⟨r-4*m,by omega⟩,true)
    have scale : stride m i = 4*m := if_pos ⟨rfl, by change r-4*m ≤ m; omega⟩
    refine ⟨i,2*t+1,by omega,Or.inl ?_⟩
    rw [scale,mid]
    change d = 8*m*t+4*m+(r-4*m)
    omega
  · let i : TileIndex m := (⟨4*m-r,by omega⟩,true)
    have scale : stride m i = 4*m := if_pos ⟨rfl, by change 4*m-r ≤ m; omega⟩
    refine ⟨i,2*t+1,by omega,Or.inr ?_⟩
    rw [scale,mid]
    change 8*m*t+4*m = d+(4*m-r)
    omega

#print axioms two_scales
end ParallelTriples.Menus
