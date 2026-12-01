import DifferenceBasis

/-! Lift a cyclic perfect difference set twice to get a sparse difference
basis of a whole integer interval, with no three-term progression. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Perfect {v : ℕ} (P : Finset (ZMod v)) : Prop :=
  ∀ h : ZMod v, h≠0 → ∃! x : ZMod v, x∈P ∧ x+h∈P

def lifted {v : ℕ} (P : Finset (ZMod v)) :=
  (P.image ZMod.val) ∪ (P.image fun x => v+x.val)

private theorem member_lift {v : ℕ} [NeZero v] {P : Finset (ZMod v)} {x : ℕ} :
    x∈lifted P ↔ x<2*v ∧ (x : ZMod v)∈P := by
  constructor
  · intro hx
    rcases mem_union.mp hx with first|second
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp first
      exact ⟨by have := z.val_lt;omega,by simpa using hz⟩
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp second
      exact ⟨by have := z.val_lt;omega,by simpa using hz⟩
  · rintro ⟨short,hx⟩
    by_cases small : x<v
    · apply mem_union_left;apply mem_image.mpr
      exact ⟨(x : ZMod v),hx,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt small]⟩
    · apply mem_union_right;apply mem_image.mpr
      refine ⟨(x : ZMod v),hx,?_⟩
      rw [ZMod.val_natCast,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : x-v<v)]
      omega

private theorem positive_cast {v d : ℕ} [NeZero v] (hi : d<v) (pos : 0<d) : (d : ZMod v)≠0 := by
  intro h;have eq := congrArg ZMod.val h
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt hi] at eq
  omega

/-- A two-period lift of perfect differences avoids even a three-term progression. -/
theorem lift_no_three {v x d : ℕ} [NeZero v] {P : Finset (ZMod v)}
    (perfect : Perfect P) (pos : 0 < d)
    (hit : x ∈ lifted P ∧ x+d ∈ lifted P ∧ x+2*d ∈ lifted P) : False := by
  obtain ⟨_,h0⟩ := member_lift.mp hit.1
  obtain ⟨_,h1⟩ := member_lift.mp hit.2.1
  obtain ⟨bound,h2⟩ := member_lift.mp hit.2.2
  have dv : d<v := by omega
  have nz := positive_cast dv pos
  have ha : (x : ZMod v)+(d : ZMod v)∈P := by simpa using h1
  have hb : (x : ZMod v)+(d : ZMod v)+(d : ZMod v)∈P := by
    simpa [two_mul,add_assoc] using h2
  obtain ⟨a,_,uniq⟩ := perfect _ nz
  have same := (uniq _ ⟨h0,ha⟩).trans (uniq _ ⟨ha,hb⟩).symm
  exact nz (by simpa using same.symm)

theorem lift_properties {v : ℕ} [NeZero v] {P : Finset (ZMod v)} (present : P.Nonempty) (perfect : Perfect P) :
    Free (lifted P) ∧ (lifted P).card≤2*P.card ∧ (∀ x∈lifted P,x<2*v) ∧
      ∀ d≤v, ∃ x∈lifted P,x+d∈lifted P := by
  refine ⟨?_,?_,fun _ hx => (member_lift.mp hx).1,?_⟩
  · intro x d pos hit
    exact lift_no_three perfect pos ⟨hit.1,hit.2.1,hit.2.2.1⟩
  · calc
      (lifted P).card ≤ (P.image ZMod.val).card+(P.image fun x => v+x.val).card := card_union_le _ _
      _ ≤ P.card+P.card := Nat.add_le_add card_image_le card_image_le
      _ = 2*P.card := by omega
  · intro d hd
    by_cases hz : (d : ZMod v)=0
    · obtain ⟨a,ha⟩ := present
      refine ⟨a.val,member_lift.mpr ⟨by have := a.val_lt;omega,by simpa using ha⟩,?_⟩
      apply member_lift.mpr
      exact ⟨by have := a.val_lt;omega,by simpa [hz] using ha⟩
    · obtain ⟨a,ha,_⟩ := perfect _ hz
      exact ⟨a.val,member_lift.mpr ⟨by have := a.val_lt;omega,by simpa using ha.1⟩,
        member_lift.mpr ⟨by have := a.val_lt;omega,by simpa using ha.2⟩⟩

#print axioms lift_no_three
#print axioms lift_properties
end ParallelTriples.Patterns
