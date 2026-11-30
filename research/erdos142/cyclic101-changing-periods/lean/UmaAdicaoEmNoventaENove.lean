import TesteExatoDePassosCiclicos
import QuatroCortesDeDuploPeriodo
import TransferenciaClasses
import OrdemDosBlocosCiclicos

/-! Each of the four exceptional supports admits exactly one additional
digit in period 99. Verified rearrangements yield narrower interval bounds. -/
namespace Erdos142SharedRepairs
open Finset Erdos142CyclicWords Erdos142SharedDigits Erdos142Periodic Erdos142Transfer
open Erdos142ExactCyclicTest (exact_test)
open Erdos142RadixOrdering
set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

def slot (i : Fin 4) : ℕ := (#[16,60,49,39] : Array ℕ)[i.val]!

private theorem old : ∀ i : Fin 4,digits 99 (word i)=ordinary i ∧ word i<2^99 := by decide +kernel

private theorem allowed : ∀ i : Fin 4, ∀ x : Fin 99,
    ((word i).testBit x.val=false ∧ window 99 (word i ||| 2^x.val) 7 0=true) ↔
      x.val=slot i := by decide +kernel

private theorem insert_word (i : Fin 4) (x : ℕ) (fits : x<99) :
    digits 99 (word i ||| 2^x)=insert x (ordinary i) := by
  rw [←(old i).1]
  ext y
  by_cases same : y=x
  · subst y
    simp [digits,Nat.testBit_or,Nat.testBit_two_pow,fits]
  · simp [digits,Nat.testBit_or,Nat.testBit_two_pow,same,Ne.symm same]

theorem unique_addition (i : Fin 4) (x : ℕ) (fits : x<99) :
    (x∉ordinary i ∧ CyclicFree 4 99 (Lift ((insert x (ordinary i)):Set ℕ))) ↔ x=slot i := by
  have size := Nat.or_lt_two_pow (old i).2 (Nat.pow_lt_pow_right (by decide : 1<2) fits)
  have afree := exact_test (level:=7) (by decide : 99≤2^7) size
  rw [insert_word i x fits,Finset.coe_insert] at afree
  have absent : x∉ordinary i ↔ (word i).testBit x=false := by
    rw [←(old i).1]
    simp [digits,fits]
  have local_ : window 99 (word i ||| 2^x) 7 0=true ↔
      CyclicFree 4 99 (Lift (insert x (ordinary i : Set ℕ))) := by
    simpa only [Nat.cast_ofNat] using afree
  exact (and_congr absent local_.symm).trans (allowed i ⟨x,fits⟩)

def word29 : ℕ := 13194018360763261577
def word30 : ℕ := 131041671946533504453

theorem six_losses_attain_thirty :
    let restored := digits 99 316912668958572821584394891915
    restored.card=30 ∧ ((ordinary 0) \ restored).card=6 ∧
      CyclicFree 4 99 (Lift (restored:Set ℕ)) := by
  dsimp only
  exact ⟨by decide +kernel,by decide +kernel,
    cyclic_of_window (level:=7) (by decide) (by decide +kernel)⟩

theorem interval29 (t : ℕ) :
    29*Set.IsAPOfLengthFree.maxCard 4 t ≤ Set.IsAPOfLengthFree.maxCard 4 ((t-1)*99+64) := by
  have ct : (digits 64 word29).card=29 := by decide +kernel
  rw [←ct]
  exact transfer (L:=63) (level:=7) (by decide) (by decide) (by decide +kernel) t

theorem interval30 (t : ℕ) :
    30*Set.IsAPOfLengthFree.maxCard 4 t ≤ Set.IsAPOfLengthFree.maxCard 4 ((t-1)*99+67) := by
  have ct : (digits 67 word30).card=30 := by decide +kernel
  rw [←ct]
  exact transfer (L:=66) (level:=7) (by decide) (by decide) (by decide +kernel) t

def base99 : Block := ⟨99,66,30,by decide⟩
def base101 : Block := ⟨101,75,31,by decide⟩

theorem order_for_every_input (ys : List Block) (perm : [base101,base99].Perm ys) (x : ℕ) :
    9999*x+6742 ≤ endpoint ys x+1 := by
  have pair : [base101,base99].Pairwise (fun a b=>ratio b≤ratio a) := by decide +kernel
  have h:=sorted_minimum _ _ pair perm x
  change 101*(99*x+66)+75 ≤ _ at h
  omega

/-- In the shorter order the same 930-fold multiplier starts 750 places earlier. -/
theorem mixed (x : ℕ) :
    930*Set.IsAPOfLengthFree.maxCard 4 (x+1) ≤ Set.IsAPOfLengthFree.maxCard 4 (9999*x+6742) := by
  let r := Set.IsAPOfLengthFree.maxCard 4
  have inner : 30*r (x+1) ≤ r (99*x+67) := by
    simpa [r,Nat.mul_comm] using interval30 (x+1)
  have outer : 31*r (99*x+67) ≤ r (9999*x+6742) := by
    rw [←show (99*x+67-1)*101+76=9999*x+6742 by omega]
    exact Erdos142ClassTransfer.transfer_76 _
  change 930*r (x+1) ≤ _
  calc
    930*r (x+1)=31*(30*r (x+1)) := by ring
    _≤_ := (Nat.mul_le_mul_left 31 inner).trans outer

#print axioms unique_addition
#print axioms six_losses_attain_thirty
#print axioms interval29
#print axioms interval30
#print axioms mixed
#print axioms order_for_every_input
end Erdos142SharedRepairs
