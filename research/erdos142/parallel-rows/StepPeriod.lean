import StepCount

namespace ParallelRows.Menus
open Finset
set_option maxHeartbeats 1500000

/-- The reciprocal set itself is primitive; its largest step is the full lcm. -/
theorem largest_shape {T : Finset ℕ} (pos : ∀ t ∈ T, 0<t) (one : 1∈T) :
    ∃ P ∈ shapes T, P.sup id=T.lcm id := by
  let L := T.lcm id
  let U := reciprocals T
  have lp : 0<L := lcm_positive pos
  have member : L∈U := mem_image.mpr ⟨1,one,Nat.div_one L⟩
  let g := U.gcd id
  have gd : g ∣ L := gcd_dvd (f:=id) member
  have gp := Nat.pos_of_dvd_of_pos gd lp
  have all : L ∣ L/g := by
    apply Finset.lcm_dvd
    intro t ht
    have dt : t ∣ L := Finset.dvd_lcm (f:=id) ht
    have cut : L/t ∈ U := mem_image.mpr ⟨t,ht,rfl⟩
    obtain ⟨b,hb⟩ : g ∣ L/t := gcd_dvd (f:=id) cut
    refine ⟨b,?_⟩
    apply Nat.eq_of_mul_eq_mul_left gp
    calc g*(L/g) = L := Nat.mul_div_cancel' gd
      _ = (L/t)*t := (Nat.div_mul_cancel dt).symm
      _ = g*(t*b) := by rw [hb]; ring
  have eq : L/g=L := Nat.le_antisymm (Nat.div_le_self _ _)
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd lp gd) gp) all)
  have gone : U.gcd id=1 := (Nat.div_eq_self.mp eq).resolve_left (Nat.ne_of_gt lp)
  have fixed : primitive U=U := by simp [primitive,gone]
  have contained : U∈shapes T := mem_image.mpr
    ⟨U,mem_erase.mpr ⟨(show U.Nonempty from ⟨L,member⟩).ne_empty,
      mem_powerset.mpr (Subset.rfl)⟩,fixed⟩
  refine ⟨U,contained,le_antisymm ?_ (le_sup (f:=id) member)⟩
  apply Finset.sup_le
  intro u hu
  exact Nat.le_of_dvd lp (reciprocals_data pos hu).2.1

def periodLength (k : ℕ) := 2*(Icc 1 (2*(k/2))).lcm id

noncomputable def increase (k H : ℕ) := (failed k (H+1)).card - (failed k H).card

private theorem peak {k : ℕ} (hk : 3≤k) (H : ℕ) :
    increase k H = (shapes (factors (k/2))).card ↔ periodLength k ∣ H+1 := by
  unfold increase
  rw [increment hk,card_filter_eq_iff]
  have L : (factors (k/2)).lcm id = periodLength k := factors_lcm (by omega)
  constructor
  · intro all
    obtain ⟨P,hP,largest⟩ := largest_shape (fun _ => factors_positive) (one_factor (show 0<k/2 by omega))
    simpa only [largest,L] using all P hP
  · intro main P hp
    exact (extrema (fun _ => factors_positive) hp).2.2.trans (L ▸ main)

/-- A shift preserves the entire sequence of increments exactly when it is a multiple of L. -/
theorem periods_iff {k p : ℕ} (hk : 3≤k) :
    (∀ H, increase k (H+p) = increase k H) ↔ periodLength k ∣ p := by
  let L := periodLength k
  have norm : (factors (k/2)).lcm id = L := factors_lcm (by omega)
  have lp : 0<L := norm ▸ lcm_positive (fun _ => factors_positive)
  constructor
  · intro periodic
    have atL : increase k (L-1) = (shapes (factors (k/2))).card :=
      (peak hk _).mpr (show L ∣ L-1+1 by rw [show L-1+1=L by omega])
    have after := (peak hk _).mp ((periodic (L-1)).trans atL)
    change L ∣ L-1+p+1 at after
    rw [show L-1+p+1=L+p by omega] at after
    exact (Nat.dvd_add_iff_right (Nat.dvd_refl L)).mpr after
  · intro hp H
    unfold increase
    rw [increment hk,increment hk]
    congr 1
    apply filter_congr
    intro P hP
    have divisor : P.sup id ∣ L := norm ▸ (extrema (fun _ => factors_positive) hP).2.2
    rw [show H+p+1=H+1+p by omega]
    exact (Nat.dvd_add_iff_left (divisor.trans hp)).symm

theorem period_positive {k : ℕ} (hk : 3≤k) : 0<periodLength k := by
  rw [show periodLength k = (factors (k/2)).lcm id from (factors_lcm (by omega)).symm]
  exact lcm_positive (fun _ => factors_positive)

theorem failure_shift {k : ℕ} (hk : 3≤k) (H : ℕ) :
    (failed k (H+periodLength k)).card = (failed k H).card + (failed k (periodLength k)).card := by
  rw [failure_count hk,failure_count hk,failure_count hk,←sum_add_distrib]
  apply sum_congr rfl
  intro P hp
  have norm : (factors (k/2)).lcm id = periodLength k := factors_lcm (by omega)
  exact Nat.add_div_of_dvd_left (norm ▸ (extrema (fun _ => factors_positive) hp).2.2)

#print axioms periods_iff
#print axioms period_positive
#print axioms failure_shift
end ParallelRows.Menus
