import BuscaPorTriplasCompativeis

/-! Bounds on the supports of prime products at the one-sixth cutoff.
An integer mask encodes a subset by its set bits at positions 0 through n-1. -/
namespace Erdos142Packing
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def sites (n m : ℕ) : Finset (Fin n) :=
  univ.filter fun j => m.testBit j.val

def pool (n : ℕ) : List ℕ :=
  (List.range (2^n)).filter fun m => decide ((sites n m).card = 3)

def meet (a b : ℕ) : Bool := (a &&& b) != 0

def single (x : ℕ) : Bool := x != 0 && ((x &&& (x-1)) == 0)

def meetTwice (a b : ℕ) : Bool :=
  meet a b && !single (a &&& b)

def permitsSwap (a b c : ℕ) : Bool :=
  let diff := a ^^^ b
  (diff &&& c) != diff

def cancels (a b c : ℕ) : Bool :=
  permitsSwap a b c && permitsSwap b c a && permitsSwap c a b

def petals (a b c : ℕ) : Bool :=
  let common := a &&& b
  single common && (common == (a &&& c)) && (common == (b &&& c))

private theorem five_checked :
    check cancels 10 (fun _ _ => true) 4 (pool 5) = true := by decide +kernel

private theorem seven_checked :
    check (fun a b c => cancels a b c && !petals a b c) 35 meet 8 (pool 7) = true := by decide +kernel

private theorem eight_checked :
    check (fun _ _ _ => true) 56 meetTwice 6 (pool 8) = true := by decide +kernel

theorem five_masks (F : Finset ℕ) (eligible : ∀ a ∈ F, a ∈ pool 5)
    (allowed : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a ≠ b → a ≠ c → b ≠ c → cancels a b c = true) :
    F.card ≤ 4 := check_sound _ _ _ _ _ _ five_checked eligible (by simp) allowed

theorem seven_masks (F : Finset ℕ) (eligible : ∀ a ∈ F, a ∈ pool 7)
    (touch : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → meet a b = true)
    (allowed : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a ≠ b → a ≠ c → b ≠ c →
      cancels a b c = true ∧ petals a b c = false) : F.card ≤ 8 := by
  apply check_sound _ _ _ _ _ _ seven_checked eligible touch
  intro a ha b hb c hc ab ac bc
  obtain ⟨yes,no⟩ := allowed a ha b hb c hc ab ac bc
  simp [yes,no]

theorem eight_masks (F : Finset ℕ) (eligible : ∀ a ∈ F, a ∈ pool 8)
    (touch : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → meetTwice a b = true) :
    F.card ≤ 6 := check_sound _ _ _ _ _ _ eight_checked eligible touch (by simp)

#print axioms five_masks
#print axioms seven_masks
#print axioms eight_masks
end Erdos142Packing
