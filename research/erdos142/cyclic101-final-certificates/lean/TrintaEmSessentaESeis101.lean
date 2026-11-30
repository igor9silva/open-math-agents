import UmaAdicaoEmNoventaENove

/-! A cyclic 30-point witness in an interval of 66 residues modulo 101,
and two integer-interval transfers obtained by composing verified digit sets. -/
namespace Erdos142NarrowThirty101
open Erdos142CyclicWords

def word : ℕ := 53217770601109853927

theorem four_free : window 101 word 7 0 = true := by decide +kernel
theorem thirty : (digits 66 word).card = 30 := by decide +kernel

theorem interval (t : ℕ) :
    30 * Set.IsAPOfLengthFree.maxCard 4 t ≤ Set.IsAPOfLengthFree.maxCard 4 ((t-1)*101+66) := by
  rw [←thirty]
  exact transfer (L:=65) (level:=7) (by decide) (by decide) four_free t

theorem twice101 (x : ℕ) :
    930 * Set.IsAPOfLengthFree.maxCard 4 (x+1) ≤ Set.IsAPOfLengthFree.maxCard 4 (10201*x+6641) := by
  let r := Set.IsAPOfLengthFree.maxCard 4
  have inner : 30*r (x+1) ≤ r (101*x+66) := by
    simpa [r,Nat.mul_comm] using interval (x+1)
  have outer : 31*r (101*x+66) ≤ r (10201*x+6641) := by
    rw [←show (101*x+66-1)*101+76=10201*x+6641 by omega]
    exact Erdos142ClassTransfer.transfer_76 _
  change 930*r (x+1) ≤ _
  calc
    930*r (x+1)=31*(30*r (x+1)) := by ring
    _≤_ := (Nat.mul_le_mul_left 31 inner).trans outer

theorem mixed (x : ℕ) :
    900 * Set.IsAPOfLengthFree.maxCard 4 (x+1) ≤ Set.IsAPOfLengthFree.maxCard 4 (9999*x+6502) := by
  let r := Set.IsAPOfLengthFree.maxCard 4
  have inner : 30*r (x+1) ≤ r (101*x+66) := by
    simpa [r,Nat.mul_comm] using interval (x+1)
  have outer : 30*r (101*x+66) ≤ r (9999*x+6502) := by
    rw [←show (101*x+66-1)*99+67=9999*x+6502 by omega]
    exact Erdos142SharedRepairs.interval30 _
  change 900*r (x+1) ≤ _
  calc
    900*r (x+1)=30*(30*r (x+1)) := by ring
    _≤_ := (Nat.mul_le_mul_left 30 inner).trans outer

#print axioms interval
#print axioms twice101
#print axioms mixed
end Erdos142NarrowThirty101
