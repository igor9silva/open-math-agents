import UnequalRows

namespace ParallelRows
set_option maxHeartbeats 0

def Forcing (k u v s d : ℕ) : Prop :=
  (∃ h, d=s*h ∧ ((h ≤ u ∧ k ≤ h+v) ∨ (k%2=0 ∧ u=k-1 ∧ v=k-1 ∧ h=k))) ∨
    ∃ r, r%2=1 ∧ 2*d=s*r ∧ r+k ≤ 2*u+1 ∧ k ≤ 2*v+1

/-- The complete criterion, for two rows of arbitrary lengths smaller than k. -/
theorem long_iff {k u v s d : ℕ} (hk : 3 ≤ k) (su : u < k) (sv : v < k)
    (hs : 0 < s) (hd : 0 < d) : Long k u v s d ↔ Forcing k u v s d := by
  have one {h : ℕ} (eq : d=s*h) : Long k u v s d ↔ Long k u v 1 h := by
    simpa only [eq,mul_one] using (scale_long (k:=k) (u:=u) (v:=v) (q:=s) (s:=1) (d:=h) (by omega) hs)
  have two {r : ℕ} (eq : 2*d=s*r) : Long k u v s d ↔ Long k u v 2 r := by
    calc Long k u v s d ↔ Long k u v (2*s) (2*d) := (scale_long (by omega) (by decide)).symm
      _ ↔ Long k u v (s*2) (s*r) := by rw [Nat.mul_comm 2 s,eq]
      _ ↔ Long k u v 2 r := scale_long (by omega) hs
  constructor
  · intro run
    obtain ⟨a,t,ht,all⟩ := run
    have big : Run k s d := ⟨a,t,ht,padded su sv all⟩
    have long : Long k u v s d := ⟨a,t,ht,all⟩
    rcases (run_iff hk hs hd).mp big with ⟨j,pos,_,shift⟩ | ⟨j,_,shift⟩
    · exact Or.inl ⟨j,shift,(integral_threshold hk su sv pos).mp ((one shift).mp long)⟩
    · exact Or.inr ⟨2*j+1,by omega,shift,(half_threshold hk su sv (by omega)).mp ((two shift).mp long)⟩
  · rintro (⟨j,eq,h⟩ | ⟨r,odd,eq,h⟩)
    · have pos : 0 < j := by by_contra! h0; simp [show j=0 by omega,eq] at hd
      exact (one eq).mpr ((integral_threshold hk su sv pos).mpr h)
    · exact (two eq).mpr ((half_threshold hk su sv odd).mpr h)

#print axioms long_iff
end ParallelRows
