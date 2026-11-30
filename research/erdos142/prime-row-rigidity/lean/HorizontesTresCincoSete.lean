import LimiarDeMaranNoPlato
import TresECincoNoPlato
import PlatoSete
import TestemunhasEsparsasPrimas

namespace Erdos142PrimeTable
open Erdos142Seven Erdos142PrimePlateau Erdos142FirstHorizon Erdos142MixedPlateau
open Erdos142SparseWitness

theorem exact_at {p h : ℕ} (prime : p.Prime) (hp : 3 ≤ p) (lo : start p ≤ h)
    (last : r p h ≤ (p-1)^2) (more : firstFailure p ≤ h+1) : firstFailure p=h+1 := by
  have iff_ := plateau_anywhere prime hp lo
  omega

theorem three : firstFailure 3=9 :=
  exact_at (h:=8) (by decide) (by decide) (by decide) Erdos142SmallPlateaus.three horizon3

theorem five : firstFailure 5=24 :=
  exact_at (h:=23) (by decide) (by decide) (by decide) Erdos142SmallPlateaus.five horizon5

theorem seven : firstFailure 7=46 :=
  exact_at (h:=45) (by decide) (by decide) (by decide) Erdos142PlatoSete.upper horizon7

theorem maranFive : w₂ 5 7=23 := by
  have z := (sharp_range (by decide : Nat.Prime 5) (by decide) (by decide : 5 ≤ 7)).2
  rw [five] at z
  exact z.mpr (by decide)

theorem maranSeven : w₂ 7 9=45 := by
  have z := (sharp_range (by decide : Nat.Prime 7) (by decide) (by decide : 7 ≤ 9)).2
  rw [seven] at z
  exact z.mpr (by decide)

#print axioms three
#print axioms five
#print axioms seven
#print axioms maranSeven
end Erdos142PrimeTable
