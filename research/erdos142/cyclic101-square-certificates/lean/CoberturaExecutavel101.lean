import FlorestaDeBlocos101
import TodasAsPalavrasMinimas

/-! A streaming verifier for modular progression certificates. Each accepted
entry adds just its covered starting words to the sound state. -/
namespace Erdos142Streaming
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142Reduction Erdos142DenseHalves
set_option maxHeartbeats 2400000

structure Entry where
  forest : Forest
  mode : ℕ
  whole : Sheet
  square : Sheet

def checks (e : Entry) (m k : ℕ) : Bool :=
  let t := forestLayout e.forest
  decide (spin t.rows e.mode 1 = e.mode ∧
    sheetChecks t.rows t.present t.absent e.mode m e.whole ∧
    sheetChecks t.rows t.present t.absent (squareScope t.rows e.mode) k e.square)

def guardOf (e : Entry) (m k page : ℕ) (h : checks e m k = true) : Exclusion m k 18 page := by
  let t := forestLayout e.forest
  have sound : spin t.rows e.mode 1 = e.mode ∧
      sheetChecks t.rows t.present t.absent e.mode m e.whole ∧
      sheetChecks t.rows t.present t.absent (squareScope t.rows e.mode) k e.square :=
    of_decide_eq_true h
  exact certifiedForest e.forest t e.mode e.whole e.square m k 18 page rfl
    sound.1 sound.2.1 sound.2.2

structure Ledger (m k : ℕ) where
  masks : Vector ℕ 128
  holds (p : Fin 128) (A : Finset G) (safe : Free A)
    (loc : quarterWord A / 2^18 = p.val)
    (hit : masks[p.val].testBit (quarterWord A % 2^18) = true) :
    A.card ≤ m ∨ (half ∩ A).card ≤ k

def empty (m k : ℕ) : Ledger m k where
  masks := Vector.replicate 128 0
  holds _ _ _ _ hit := by simp at hit

def record {m k : ℕ} (acc : Ledger m k) (p : Fin 128) (g : Exclusion m k 18 p.val) :
    Ledger m k where
  masks := acc.masks.set p.val (acc.masks[p.val] ||| g.mask)
  holds j A safe loc hit := by
    by_cases e : p.val = j.val
    · obtain rfl : p = j := Fin.ext e
      rw [Vector.getElem_set_self, Nat.testBit_or, Bool.or_eq_true] at hit
      exact hit.elim (acc.holds p A safe loc) (g.holds A safe loc)
    · rw [Vector.getElem_set_ne _ _ e] at hit
      exact acc.holds j A safe loc hit

def combine {m k : ℕ} (a b : Ledger m k) : Ledger m k where
  masks := Vector.ofFn fun p => a.masks[p.val] ||| b.masks[p.val]
  holds p A safe loc hit := by
    simp only [Vector.getElem_ofFn,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (a.holds p A safe loc) (b.holds p A safe loc)

def covers {m k : ℕ} (acc : Ledger m k) (expected : ℕ → ℕ) : Bool :=
  decide (∀ p : Fin 128, expected p.val &&& acc.masks[p.val] = expected p.val)

theorem coverageAt {m k : ℕ} {acc : Ledger m k} {expected : ℕ → ℕ}
    (h : covers acc expected = true) (p : Fin 128) :
    expected p.val &&& acc.masks[p.val] = expected p.val := by
  unfold covers at h
  exact (of_decide_eq_true h) p

def complete32 (acc : Ledger 31 18) : Bool :=
  covers acc bitmap10

/-- Acceptance of every required starting word rules out every unrestricted
32-set, including 32-point subsets of a still larger candidate. -/
theorem upper_of_complete (acc : Ledger 31 18) (verified : complete32 acc = true)
    (A : Finset G) (safe : Free A) : A.card ≤ 31 := by
  by_contra! large
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (show 32 ≤ A.card by omega)
  have uf : Free U := by
    intro a d nz bad
    exact safe a d nz ⟨sub bad.1,sub bad.2.1,sub bad.2.2.1,sub bad.2.2.2⟩
  obtain ⟨B,bc,bf,bh,bq,minimal⟩ := global_thirty_two_start U sz uf
  have hit := inTab10 B bf bq minimal
  have bounded := word_bounded B
  let p : Fin 128 := ⟨quarterWord B / 2^18, by omega⟩
  unfold complete32 at verified
  have h := acc.holds p B bf rfl (Erdos142ParallelColors.subset_bit (coverageAt verified p) hit)
  omega

#print axioms guardOf
#print axioms upper_of_complete
end Erdos142Streaming
