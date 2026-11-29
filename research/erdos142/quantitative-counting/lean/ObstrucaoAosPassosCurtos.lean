import GradesDiadicas

/-! A uniform ordinary-grid pair estimate has a genuine short-step
obstruction. Two points separated by lcm(1,...,D) collide in almost every
shift of every step at most D, whenever the grid is longer than the lcm. -/
namespace Erdos142ShortStepObstruction
open Finset Real Erdos142PollardGrid Erdos142DyadicGrid
set_option maxHeartbeats 1700000

theorem common_multiple_overlap {D m x L : ℕ} (P : Finset ℕ)
    (cap : ∀ p ∈ P, p≤D) (pos : ∀ p ∈ P, 0<p) (multiple : ∀ p ∈ P, p∣L) :
    P.card*(m-L) ≤ ((hits P D m x)∩(hits P D m (x+L))).card := by
  by_cases room : L ≤ m
  · let len := m-L
    let start := x+D*L
    have fix : start+D*len=x+D*m := by
      dsimp [start,len]
      rw [Nat.add_assoc,←Nat.mul_add,show L+(m-L)=m by omega]
    have sub : hits P D len start ⊆ hits P D m x ∩ hits P D m (x+L) := by
      rintro ⟨p,b⟩ h
      obtain ⟨hp,i,hi,e⟩ := (mem_hits cap).mp h
      rw [fix] at e
      obtain ⟨il,iu⟩ := mem_Icc.mp hi
      have small : i ≤ m-L := iu
      obtain ⟨v,vd⟩ := multiple p hp
      have vl : v≤L := vd ▸ (by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right v (pos p hp))
      apply mem_inter.mpr
      refine ⟨(mem_hits cap).mpr ⟨hp,i,mem_Icc.mpr ⟨il,by omega⟩,e⟩,?_⟩
      refine (mem_hits cap).mpr ⟨hp,i+v,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,e,←vd]
      omega
    simpa only [single cap pos start] using card_le_card sub
  · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ L)]

theorem lcm_overlap {D m x : ℕ} (P : Finset ℕ) (cap : ∀ p ∈ P, p≤D) (pos : ∀ p ∈ P, 0<p) :
    P.card*(m-Nat.lcmUpto D) ≤
      ((hits P D m x) ∩ (hits P D m (x+Nat.lcmUpto D))).card := by
  apply common_multiple_overlap P cap pos
  intro p hp
  exact Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨pos p hp,cap p hp⟩)

theorem lcm_growth (D : ℕ) : (Nat.lcmUpto D:ℝ) ≤ exp ((log 4+4)*(D:ℝ)) := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) D)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  exact (log_le_iff_le_exp (by exact_mod_cast Nat.lcmUpto_pos D)).mp h

/-- An explicit obstruction already inside [n]. If the target grid m exceeds
twice the lcm, the pair collision probability is at least half the singleton
probability, independently of the selection of steps. -/
theorem half_collision {D m n : ℕ} (P : Finset ℕ)
    (cap : ∀ p ∈ P, p≤D) (pos : ∀ p ∈ P, 0<p)
    (inside : Nat.lcmUpto D<n) (long : 2*Nat.lcmUpto D ≤ m) :
    ∃ x y : ℕ, 1≤x ∧ x<y ∧ y≤n ∧
      (hits P D m x).card ≤ 2*((hits P D m x)∩(hits P D m y)).card := by
  let L := Nat.lcmUpto D
  have lp : 0<L := Nat.lcmUpto_pos _
  refine ⟨1,1+L,by decide,by omega,by dsimp [L]; omega,?_⟩
  have h := lcm_overlap (x:=1) (m:=m) P cap pos
  have mr : m≤2*(m-L) := by dsimp [L]; omega
  rw [single cap pos]
  change P.card*m ≤ 2*((hits P D m 1)∩(hits P D m (1+L))).card
  calc
    _ ≤ P.card*(2*(m-L)) := Nat.mul_le_mul_left _ mr
    _ = 2*(P.card*(m-L)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

#print axioms lcm_overlap
#print axioms half_collision
end Erdos142ShortStepObstruction
