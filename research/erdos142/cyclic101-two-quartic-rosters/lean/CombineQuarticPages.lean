import TypedQuarticPages

namespace Erdos142NewPages
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SplitTrees Erdos142ClassifiedForest Erdos142SquareExamples
open Erdos142ClassOrbits Erdos142Classes Erdos142FourPages Erdos142AffineNormal

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 3500000

def added (a : Page (outcome 30 17) 14) (b : Page (outcome 30 17) 18) :
    (p : ℕ) → Page (outcome 30 17) p
  | 14 => a
  | 18 => b
  | p => Page.empty p

private theorem extended {w l r : ℕ} (covered : w &&& l = w) : w &&& (l ||| r) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x : ℕ => x.testBit i) covered
  simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
  cases hw : w.testBit i <;> cases hl : l.testBit i <;> simp_all

private theorem new_cover (a : Page (outcome 30 17) 14) (b : Page (outcome 30 17) 18)
    (ca : required9 14 &&& a.mask = required9 14) (cb : required9 18 &&& b.mask = required9 18)
    (n : ℕ) (loc : n=14 ∨ n=18) : required9 n &&& (added a b n).mask = required9 n := by
  rcases loc with rfl | rfl
  · exact ca
  · exact cb

private theorem split_pending : ∀ p : Fin 128, p.val ∈ remainingSixteen →
    p.val < 14 ∨ p.val=14 ∨ p.val=18 := by decide +kernel

theorem after_two (a : Page (outcome 30 17) 14) (b : Page (outcome 30 17) 18)
    (ca : required9 14 &&& a.mask = required9 14) (cb : required9 18 &&& b.mask = required9 18)
    (rest : Register 30 17) (fills : ∀ p : Fin 128, p.val < 14 →
      required9 p.val &&& rest.masks[p.val] = required9 p.val) : NormalClassification := by
  apply remaining_sixteen (unite (toRegister (fun p => added a b p.val)) rest)
  intro p pending
  simp only [unite,toRegister,Vector.getElem_ofFn]
  rcases split_pending p pending with old | fresh
  · rw [Nat.or_comm]; exact extended (fills p old)
  · exact extended (new_cover a b ca cb p.val fresh)

#print axioms after_two
end Erdos142NewPages
