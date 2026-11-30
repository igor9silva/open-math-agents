import FlorestaDosQuartos

/-! A forest can use two different reasons at its leaves. A global leaf
colors the whole field. A local leaf colors the square template only. -/
namespace Erdos142QuarterForest
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142ParallelColors
set_option maxHeartbeats 2700000

def Forest.checkedPath (f : Forest) (t : Batch) (x : G) : Prop :=
  get t.pos x &&& f.permitted x true=get t.pos x ∧
    get t.neg x &&& f.permitted x false=get t.neg x

def atSite (t : Batch) (cap : ℕ) (S : Finset G) (x : G) : Prop :=
  x∈S → quickCover t x=true ∧ colorCheck t cap x=0 ∧
    ∀ y : G,y∈S → x.val<y.val → quickPair t x y=true

def jointRow (f : Forest) (g q : Batch) (m k i : ℕ) : Prop :=
  let x : G:=i
  f.checkedPath g x ∧ f.checkedPath q x ∧ atSite g m univ x ∧ atSite q k half x

instance (f : Forest) (g q : Batch) (m k i : ℕ) : Decidable (jointRow f g q m k i) := by
  unfold jointRow Forest.checkedPath atSite;infer_instance

theorem one_budget {f : Forest} {t : Batch} {cap j : ℕ} {S A : Finset G}
    (live : t.ones.testBit j=true) (safe : Free A)
    (facts : ∀ x v,(f.permitted x v).testBit j=true → decide (x∈A)=v)
    (paths : ∀ x,f.checkedPath t x) (sites : ∀ x,atSite t cap S x) : (S∩A).card≤cap := by
  have pos : Known t j A := by
    intro x h
    exact of_decide_eq_true (facts x true (subset_bit (paths x).1 h))
  have neg : Excluded t j A := by
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro h
    exact of_decide_eq_false (facts x false (subset_bit (paths x).2 h)) hx
  exact lane_bound live pos neg safe (fun x hx => covered ((sites x hx).1))
    (fun x hx => (sites x hx).2.1) (fun x hx y hy xy => pair_checked ((sites x hx).2.2 y hy xy))

theorem alternative {f : Forest} {g q : Batch} {m k : ℕ}
    (full : g.ones ||| q.ones=2^f.size-1)
    (all_ : ∀ i : Fin 101,jointRow f g q m k i.val)
    (A : Finset G) (safe : Free A) (member : f.Has (quarterWord A)) :
    A.card ≤ m ∨ (half∩A).card ≤ k := by
  obtain ⟨j,lt,facts⟩:=f.pick A member
  have on : (2^f.size-1).testBit j=true := by simp [lt]
  rw [←full,Nat.testBit_or,Bool.or_eq_true] at on
  have rows (x : G) : f.checkedPath g x ∧ f.checkedPath q x ∧ atSite g m univ x ∧ atSite q k half x := by
    simpa only [jointRow,ZMod.natCast_zmod_val] using all_ ⟨x.val,ZMod.val_lt x⟩
  rcases on with gHit|local_
  · left
    simpa only [univ_inter] using one_budget gHit safe facts
      (fun x => (rows x).1) (fun x => (rows x).2.2.1)
  · exact Or.inr (one_budget local_ safe facts (fun x => (rows x).2.1) (fun x => (rows x).2.2.2))

#print axioms alternative
end Erdos142QuarterForest
