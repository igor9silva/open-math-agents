import CaminhosDeColoracoesParalelas

/-! Short-circuit empty lane intersections before expanding progression
witnesses. Each row certifies one physical residue for every leaf. -/
namespace Erdos142ParallelColors
open Finset Erdos142Reduction
set_option maxHeartbeats 1800000

def quickCover (t : Batch) (x : G) : Bool :=
  let missing:= t.ones &&& (t.ones ^^^ get t.can x) &&& (t.ones ^^^ get t.neg x)
  missing==0 || (missing &&& (t.ones ^^^ single t x))==0

def quickPair (t : Batch) (x y : G) : Bool :=
  let both:=get t.can x &&& get t.can y
  both==0 || (let together:=both &&& sameColor t.ones (labels t x) (labels t y)
              together==0 || (together &&& (t.ones ^^^ pair t x y))==0)

theorem covered {t : Batch} {x : G} (h : quickCover t x=true) : coverCheck t x=0 := by
  unfold quickCover at h
  rcases Bool.or_eq_true_iff.mp h with zero|ok
  · simp only [coverCheck,eq_of_beq zero,Nat.zero_and]
  · exact eq_of_beq ok

theorem pair_checked {t : Batch} {x y : G} (h : quickPair t x y=true) : pairCheck t x y=0 := by
  unfold quickPair at h
  rcases Bool.or_eq_true_iff.mp h with a|rest
  · simp only [pairCheck,eq_of_beq a,Nat.zero_and]
  · rcases Bool.or_eq_true_iff.mp rest with b|ok
    · simp only [pairCheck,eq_of_beq b,Nat.zero_and]
    · exact eq_of_beq ok

def row (c : Cases) (t : Batch) (root cap i : ℕ) : Prop :=
  let x : G:=i
  pathCheck c t root 0 x ∧ quickCover t x=true ∧ colorCheck t cap x=0 ∧
    ∀ y : G,i<y.val → quickPair t x y=true

instance (c : Cases) (t : Batch) (root cap i : ℕ) : Decidable (row c t root cap i) := by
  unfold row;infer_instance

theorem unrestricted {c : Cases} {t : Batch} {root cap : ℕ} {A : Finset G}
    (size : t.ones=2^c.size-1) (rows : ∀ i : Fin 101,row c t root cap i.val)
    (safe : Free A) (contains_ : ∀ x : G,root.testBit x.val=true → x∈A) : A.card≤cap := by
  have all_ (x : G) : pathCheck c t root 0 x ∧ quickCover t x=true ∧ colorCheck t cap x=0 ∧
      ∀ y : G,x.val<y.val → quickPair t x y=true := by
    simpa only [row,ZMod.natCast_zmod_val] using rows ⟨x.val,ZMod.val_lt x⟩
  simpa only [univ_inter] using tree_bound (S:=univ) size (fun x => (all_ x).1)
    contains_ (by simp) safe (fun x _ => covered (all_ x).2.1) (fun x _ => (all_ x).2.2.1)
    (fun x _ y _ xy => pair_checked ((all_ x).2.2.2 y xy))

#print axioms unrestricted
end Erdos142ParallelColors
