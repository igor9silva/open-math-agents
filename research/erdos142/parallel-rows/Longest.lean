import UnequalClassification

namespace ParallelRows
set_option maxHeartbeats 0

/-- The longest progression in two nonempty parallel rows at positive displacement. -/
def longest (u v s d : ℕ) : ℕ :=
  let base := max 2 (max u v)
  let h := d / s
  let j := (2*d) / s
  if d = s*h then
    if h ≤ u then max base (h+v)
    else if h = u+1 ∧ u = v ∧ u%2 = 1 then u+1
    else base
  else if 2*d = s*j ∧ j%2 = 1 then max base (min (2*u+1-j) (2*v+1))
  else base

private theorem baseline {k u v s d : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (hd : 0 < d)
    (bound : k ≤ max 2 (max u v)) : Long k u v s d := by
  rcases le_max_iff.mp bound with two | row
  · refine ⟨0,d,hd,?_⟩
    intro i hi
    have choices : i=0 ∨ i=1 := by omega
    rcases choices with rfl | rfl
    · exact Or.inl ⟨0,by omega,by simp⟩
    · exact Or.inr ⟨0,by omega,by simp⟩
  · rcases le_max_iff.mp row with first | second
    · exact ⟨0,s,hs,fun i hi => Or.inl ⟨i,by omega,rfl⟩⟩
    · exact ⟨d,s,hs,fun i hi => Or.inr ⟨i,by omega,rfl⟩⟩

private theorem forcing_normal {k u v s d : ℕ} (hs : 0 < s) :
    Forcing k u v s d ↔
      (d=s*(d/s) ∧ ((d/s ≤ u ∧ k ≤ d/s+v) ∨ (k%2=0 ∧ u=k-1 ∧ v=k-1 ∧ d/s=k))) ∨
      (2*d=s*((2*d)/s) ∧ ((2*d)/s)%2=1 ∧ (2*d)/s+k ≤ 2*u+1 ∧ k ≤ 2*v+1) := by
  constructor
  · rintro (⟨h,eq,rest⟩ | ⟨r,odd,eq,rest⟩)
    · have hval : d/s=h := by rw [eq,Nat.mul_div_cancel_left _ hs]
      exact Or.inl (hval.symm ▸ (And.intro eq rest))
    · have rval : (2*d)/s=r := by rw [eq,Nat.mul_div_cancel_left _ hs]
      rw [rval]
      exact Or.inr ⟨eq,odd,rest⟩
  · rintro (⟨eq,rest⟩ | ⟨eq,odd,rest⟩)
    · exact Or.inl ⟨_,eq,rest⟩
    · exact Or.inr ⟨_,odd,eq,rest⟩

theorem long_iff_le_longest {k u v s d : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < s) (hd : 0 < d) : Long k u v s d ↔ k ≤ longest u v s d := by
  have incompatible (eq : d=s*(d/s)) : (2*d)/s=2*(d/s) := by
    have fact : 2*d=s*(2*(d/s)) := by calc
      2*d = 2*(s*(d/s)) := congrArg (2*·) eq
      _ = _ := by ring
    rw [fact,Nat.mul_div_cancel_left _ hs]
  by_cases small : k ≤ max 2 (max u v)
  · have fits : k ≤ longest u v s d := by
      simp only [longest]
      split
      · split
        · omega
        · split <;> omega
      · split <;> omega
    exact iff_of_true (baseline hu hv hs hd small) fits
  · have lim : 3 ≤ k := by omega
    rw [long_iff lim (by omega) (by omega) hs hd, forcing_normal hs]
    simp only [longest]
    by_cases integral : d=s*(d/s)
    · have even := incompatible integral
      rw [if_pos integral]
      split
      · omega
      · split <;> omega
    · rw [if_neg integral]
      split <;> omega

/-- The displayed length is attained, and every attained length is at most it. -/
theorem longest_attained {u v s d : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (hd : 0 < d) :
    Long (longest u v s d) u v s d ∧ ∀ k, Long k u v s d → k ≤ longest u v s d :=
  ⟨(long_iff_le_longest hu hv hs hd).mpr le_rfl, fun _ => (long_iff_le_longest hu hv hs hd).mp⟩

#print axioms long_iff_le_longest
#print axioms longest_attained
end ParallelRows
