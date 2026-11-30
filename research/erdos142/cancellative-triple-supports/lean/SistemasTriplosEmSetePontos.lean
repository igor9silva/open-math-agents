import TriplasSobreSeteEOitoPrimos

/-! Finite set statements for the triple systems used at a one-sixth cutoff.
This second computation works directly with unions and intersections of
finite sets. -/
namespace Erdos142Packing
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def triples (n : ℕ) := (pool n).map (sites n)

def cancellative {α : Type*} [DecidableEq α] (A B C : Finset α) : Bool :=
  decide (A ∪ C ≠ B ∪ C ∧ B ∪ A ≠ C ∪ A ∧ C ∪ B ≠ A ∪ B)

def sunflower {α : Type*} [DecidableEq α] (A B C : Finset α) : Bool :=
  decide ((A ∩ B).card = 1 ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)

private theorem covers_five : ∀ A : Finset (Fin 5), A.card = 3 → A ∈ triples 5 := by decide +kernel
private theorem covers_seven : ∀ A : Finset (Fin 7), A.card = 3 → A ∈ triples 7 := by decide +kernel
private theorem covers_eight : ∀ A : Finset (Fin 8), A.card = 3 → A ∈ triples 8 := by decide +kernel

private theorem check_five_sets :
    check cancellative 10 (fun _ _ => true) 4 (triples 5) = true := by decide +kernel

private theorem check_seven_sets :
    check (fun A B C => cancellative A B C && !sunflower A B C) 35
      (fun A B => decide ((A ∩ B).Nonempty)) 8 (triples 7) = true := by decide +kernel

private theorem check_eight_sets :
    check (fun _ _ _ => true) 56 (fun A B => decide (2 ≤ (A ∩ B).card)) 6 (triples 8) = true := by
  decide +kernel

def CancelFamily {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C → A ∪ C ≠ B ∪ C

private theorem three_cancel {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (cancel : CancelFamily F) {A B C : Finset α} (a : A ∈ F) (b : B ∈ F)
    (c : C ∈ F) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) : cancellative A B C = true := by
  apply decide_eq_true
  exact ⟨cancel _ a _ b _ c ab ac bc,cancel _ b _ c _ a bc ab.symm ac.symm,
    cancel _ c _ a _ b ac.symm bc.symm ab⟩

theorem five_sites (F : Finset (Finset (Fin 5))) (uniform : ∀ A ∈ F, A.card = 3)
    (cancel : CancelFamily F) : F.card ≤ 4 := by
  apply check_sound _ _ _ _ _ _ check_five_sets (fun a h => covers_five a (uniform a h)) (by simp)
  exact fun _ a _ b _ c ab ac bc => three_cancel cancel a b c ab ac bc

theorem seven_sites (F : Finset (Finset (Fin 7))) (uniform : ∀ A ∈ F, A.card = 3)
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    (cancel : CancelFamily F)
    (noPetals : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      ¬ ((A ∩ B).card = 1 ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)) : F.card ≤ 8 := by
  apply check_sound _ _ _ _ _ _ check_seven_sets (fun a h => covers_seven a (uniform a h))
    (fun a ha b hb ne => decide_eq_true (intersecting a ha b hb ne))
  intro A a B b C c ab ac bc
  simp [three_cancel cancel a b c ab ac bc,sunflower,noPetals A a B b C c ab ac bc]

theorem eight_sites (F : Finset (Finset (Fin 8))) (uniform : ∀ A ∈ F, A.card = 3)
    (overlap : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 2 ≤ (A ∩ B).card) : F.card ≤ 6 := by
  apply check_sound _ _ _ _ _ _ check_eight_sets (fun a h => covers_eight a (uniform a h))
    (fun a ha b hb ne => decide_eq_true (overlap a ha b hb ne)) (by simp)

#print axioms five_sites
#print axioms seven_sites
#print axioms eight_sites
end Erdos142Packing
