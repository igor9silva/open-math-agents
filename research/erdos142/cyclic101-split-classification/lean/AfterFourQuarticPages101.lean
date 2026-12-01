import RemainingClassificationPages101
import SoleQuarticPlacement101

/-! Four additional quartic pages suffice to reduce the remaining global obligation to sixteen. -/
namespace Erdos142FourPages
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SquareExamples Erdos142ClassifiedForest Erdos142AffineNormal
open Erdos142SplitTrees Erdos142SolePlacement Erdos142ClassifiedPages
open Erdos142ParallelColors (subset_bit)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 3500000

abbrev Single := Result 30 17 ({decoded soleMask} : Finset (Finset G))
abbrev NoModel := Result 30 17 (∅ : Finset (Finset G))

structure Four where
  p15 : Page Single 15
  p19 : Page NoModel 19
  p20 : Page NoModel 20
  p21 : Page NoModel 21
  c15 : required9 15 &&& p15.mask = required9 15
  c19 : required9 19 &&& p19.mask = required9 19
  c20 : required9 20 &&& p20.mask = required9 20
  c21 : required9 21 &&& p21.mask = required9 21

private theorem single_ok (A : Finset G) (h : Single A) : outcome 30 17 A := by
  rcases h with small | sparse | sole
  · exact Or.inl small
  · exact Or.inr (Or.inl sparse)
  · rw [mem_singleton.mp sole]; exact Or.inr (Or.inr sole_known)
private theorem no_ok (A : Finset G) (h : NoModel A) : outcome 30 17 A := by
  rcases h with small | sparse | empty
  · exact Or.inl small
  · exact Or.inr (Or.inl sparse)
  · simp at empty

def newAt (g : Four) : (p : ℕ) → Page (outcome 30 17) p
  | 15 => g.p15.map single_ok
  | 19 => g.p19.map no_ok
  | 20 => g.p20.map no_ok
  | 21 => g.p21.map no_ok
  | p => Page.empty p

def remainingSixteen : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18}

private theorem new_cover (g : Four) (n : ℕ) (fresh : n=15 ∨ n=19 ∨ n=20 ∨ n=21) :
    required9 n &&& (newAt g n).mask = required9 n := by
  rcases fresh with rfl | rfl | rfl | rfl
  · simpa only [newAt,Page.map] using g.c15
  · simpa only [newAt,Page.map] using g.c19
  · simpa only [newAt,Page.map] using g.c20
  · simpa only [newAt,Page.map] using g.c21

private theorem partition : ∀ p : Fin 128, p.val ∈ remainingPages →
    p.val ∈ remainingSixteen ∨ p.val=15 ∨ p.val=19 ∨ p.val=20 ∨ p.val=21 := by decide +kernel

private theorem fill_union {w l r : ℕ} (covered : w &&& l = w) : w &&& (l ||| r) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x : ℕ => x.testBit i) covered
  simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
  cases hw : w.testBit i <;> cases hl : l.testBit i <;> simp_all

theorem reduction (g : Four) (rest : Register 30 17)
    (fills : ∀ p : Fin 128, p.val ∈ remainingSixteen →
      required9 p.val &&& rest.masks[p.val] = required9 p.val) : NormalClassification := by
  apply classification_from_twenty (unite (toRegister (fun p => newAt g p.val)) rest)
  intro p pending
  simp only [unite,toRegister,Vector.getElem_ofFn]
  rcases partition p pending with old | h
  · rw [Nat.or_comm]; exact fill_union (fills p old)
  · exact fill_union (new_cover g p.val h)

private theorem tracked {P : Finset G → Prop} {p : ℕ} (g : Page P p)
    (c : required9 p &&& g.mask = required9 p) {A : Finset G}
    (safe : Free A) (q : 9 ≤ (quarter ∩ A).card)
    (rot : ∀ i : Fin 25, quarterWord A ≤ rotate25 (quarterWord A) i.val)
    (loc : quarterWord A / 2^18 = p) : P A := by
  have hit := in_required9 A safe q rot
  rw [loc] at hit
  exact g.holds A safe loc (subset_bit c hit)

def fourLabels (A : Finset G) : Prop :=
  let p := quarterWord A / 2^18
  p=15 ∨ p=19 ∨ p=20 ∨ p=21

def qualifies (A : Finset G) : Prop :=
  Free A ∧ 31 ≤ A.card ∧ 18 ≤ (half ∩ A).card ∧ 9 ≤ (quarter ∩ A).card ∧
    (∀ i : Fin 25, quarterWord A ≤ rotate25 (quarterWord A) i.val) ∧ fourLabels A

theorem unique_if_filled (g : Four) : ∀ A : Finset G, qualifies A ↔ A = decoded soleMask := by
  intro A
  constructor
  · rintro ⟨safe,size,h,q,rot,page⟩
    have impossible (z : NoModel A) : False := by
      rcases z with small | sparse | empty
      · omega
      · omega
      · simp at empty
    rcases page with p | p | p | p
    · rcases tracked g.p15 g.c15 safe q rot p with small | sparse | sole
      · omega
      · omega
      · exact mem_singleton.mp sole
    · exact (impossible (tracked g.p19 g.c19 safe q rot p)).elim
    · exact (impossible (tracked g.p20 g.c20 safe q rot p)).elim
    · exact (impossible (tracked g.p21 g.c21 safe q rot p)).elim
  · rintro rfl
    obtain ⟨sz,h,q,w,rot⟩ := sole_statistics
    refine ⟨sole_free,by omega,by omega,by omega,rot,Or.inl ?_⟩
    rw [w]; decide

#print axioms reduction
#print axioms unique_if_filled
end Erdos142FourPages
