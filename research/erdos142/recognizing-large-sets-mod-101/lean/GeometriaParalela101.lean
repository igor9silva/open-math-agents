import RotacoesDeBlocos101
import ColoracoesEmParalelo

/-! Detect forbidden singleton and pair extensions at every origin and
on every search leaf with the same cyclic rotations. The finite pattern
checks concern actual progressions in the field. -/
namespace Erdos142Packed
open Finset Erdos142Reduction
set_option maxHeartbeats 3500000
set_option maxRecDepth 60000

def readAt (W j : ℕ) (x : G) := sample W j x.val
def spin (n W : ℕ) (r : G) := rotate n r.val W

theorem spin_at (n W j : ℕ) (x r : G) (row : j<n) :
    readAt (spin n W r) j x=readAt W j (x+r) := by
  rw [readAt,spin,rotate_at _ _ _ _ _ (ZMod.val_lt _) row (ZMod.val_lt _),readAt,ZMod.val_add]

structure TriplePattern where
  u : G
  v : G
  w : G
  start : G
  step : G

structure PairPattern where
  u : G
  v : G
  start : G
  step : G

def singles : List TriplePattern := (List.range 50).flatMap fun i =>
  let d : G := i+1
  [⟨d,2*d,3*d,0,d⟩,⟨-d,d,2*d,-d,d⟩,⟨-(2*d),-d,d,-(2*d),d⟩,
   ⟨-(3*d),-(2*d),-d,-(3*d),d⟩]

def pairs (r : G) : List PairPattern :=
  let h:=51*r
  let t:=34*r
  [⟨2*r,3*r,0,r⟩,⟨-r,2*r,-r,r⟩,⟨-(2*r),-r,-(2*r),r⟩,
   ⟨h,3*h,0,h⟩,⟨-h,h,-h,h⟩,⟨t,2*t,0,t⟩]

def advances (S : Finset G) (a d : G) :=
  d≠0 ∧ a∈S ∧ a+d∈S ∧ a+2*d∈S ∧ a+3*d∈S

instance (S : Finset G) (a d : G) : Decidable (advances S a d) := by
  unfold advances; infer_instance

private theorem valid_singles : ∀ t∈singles, advances {0,t.u,t.v,t.w} t.start t.step := by
  decide +kernel
private theorem valid_pairs : ∀ r : G, r≠0 → ∀t∈pairs r, advances {0,r,t.u,t.v} t.start t.step := by
  decide +kernel

private theorem avoid {S A : Finset G} {x a d : G} (hub : advances S a d)
    (safe : Free A) (marked : ∀ r∈S,x+r∈A) : False := by
  obtain ⟨pos,h0,h1,h2,h3⟩:=hub
  exact safe (x+a) d pos ⟨marked _ h0,by simpa only [add_assoc] using marked _ h1,
    by simpa only [add_assoc] using marked _ h2,by simpa only [add_assoc] using marked _ h3⟩

def Known (W j : ℕ) (A : Finset G) := ∀ z : G,readAt W j z=true → z∈A

def singleWord (n W : ℕ) :=
  Erdos142ParallelColors.unionWords (fun t => spin n W t.u &&& spin n W t.v &&& spin n W t.w) singles

def pairWord (n W : ℕ) (r : G) :=
  Erdos142ParallelColors.unionWords (fun t => spin n W t.u &&& spin n W t.v) (pairs r)

private theorem at_and (u v j : ℕ) (x : G) :
    readAt (u &&& v) j x = (readAt u j x && readAt v j x) := Nat.testBit_and _ _ _

theorem single_absent {n W j : ℕ} {A : Finset G} {x : G} (row : j<n) (safe : Free A)
    (known : Known W j A) (hx : x∈A) : readAt (singleWord n W) j x=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨t,ht,marks⟩:=(Erdos142ParallelColors.union_bit _ _ _).mp hit
  change readAt (spin n W t.u &&& spin n W t.v &&& spin n W t.w) j x=true at marks
  simp only [at_and,Bool.and_eq_true_iff,spin_at _ _ _ _ _ row] at marks
  apply avoid (x:=x) (valid_singles t ht) safe
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simpa using hx
  · exact known _ marks.1.1
  · exact known _ marks.1.2
  · exact known _ marks.2

theorem pair_absent {n W j : ℕ} {A : Finset G} {x r : G} (row : j<n) (nz : r≠0)
    (safe : Free A) (known : Known W j A) (hx : x∈A) (hy : x+r∈A) :
    readAt (pairWord n W r) j x=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨t,ht,marks⟩:=(Erdos142ParallelColors.union_bit _ _ _).mp hit
  change readAt (spin n W t.u &&& spin n W t.v) j x=true at marks
  simp only [at_and,Bool.and_eq_true_iff,spin_at _ _ _ _ _ row] at marks
  apply avoid (x:=x) (valid_pairs r nz t ht) safe
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · simpa using hx
  · exact hy
  · exact known _ marks.1
  · exact known _ marks.2

#print axioms single_absent
#print axioms pair_absent
end Erdos142Packed
