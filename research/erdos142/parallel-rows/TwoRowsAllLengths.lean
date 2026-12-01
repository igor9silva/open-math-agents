import TwoRowsScaling

namespace ParallelRows
set_option maxHeartbeats 0

def Obstruction (k s d : ℕ) : Prop :=
  (∃ j, 0 < j ∧ j ≤ 2*(k/2) ∧ d=s*j) ∨
    ∃ j < k/2, 2*d=s*(2*j+1)

private theorem integral_run {k s d j : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (shift : d=s*j) :
    Run k s d ↔ Run k 1 j := by
  simpa only [shift,mul_one] using (scale_run (k:=k) (q:=s) (s:=1) (d:=j) (by omega) hs)

private theorem doubled_run {k s d r : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (shift : 2*d=s*r) :
    Run k s d ↔ Run k 2 r := by
  calc Run k s d ↔ Run k (2*s) (2*d) := (scale_run (by omega) (by decide)).symm
    _ ↔ Run k (s*2) (s*r) := by rw [Nat.mul_comm 2 s,shift]
    _ ↔ Run k 2 r := scale_run (by omega) hs

theorem run_iff {k s d : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (hd : 0 < d) :
    Run k s d ↔ Obstruction k s d := by
  constructor
  · intro run
    by_cases integral : s ∣ d
    · obtain ⟨j,shift⟩ := integral
      have positive : 0 < j := by by_contra! z; simp [show j=0 by omega,shift] at hd
      exact Or.inl ⟨j,positive,(unit_iff hk positive).mp ((integral_run hk hs shift).mp run),shift⟩
    · obtain ⟨r,shift⟩ := divides_twice hk run
      have odd : r%2=1 := by
        by_contra notOdd
        have even : r=2*(r/2) := by omega
        apply integral
        refine ⟨r/2,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
        calc 2*d=s*r := shift
          _=s*(2*(r/2)) := congrArg (s*·) even
          _=2*(s*(r/2)) := by ring
      have small := (odd_iff hk odd).mp ((doubled_run hk hs shift).mp run)
      exact Or.inr ⟨r/2,by omega,shift.trans (congrArg (s*·) (show r=2*(r/2)+1 by omega))⟩
  · rintro (⟨j,pos,small,shift⟩ | ⟨j,small,shift⟩)
    · exact (integral_run hk hs shift).mpr ((unit_iff hk pos).mpr small)
    · apply (doubled_run hk hs shift).mpr
      exact (odd_iff hk (by omega)).mpr (by omega)

theorem even_odd_coincidence {m s d : ℕ} (hm : 2 ≤ m) (hs : 0 < s) (hd : 0 < d) :
    Run (2*m) s d ↔ Run (2*m+1) s d := by
  rw [run_iff (by omega) hs hd,run_iff (by omega) hs hd]
  unfold Obstruction
  rw [show (2*m)/2=m by omega,show (2*m+1)/2=m by omega]

#print axioms run_iff
#print axioms even_odd_coincidence
end ParallelRows
