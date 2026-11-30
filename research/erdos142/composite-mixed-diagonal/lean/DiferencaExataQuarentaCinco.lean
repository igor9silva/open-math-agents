import PerfilIntegralAteDiagonal
import FimDaFaixaEntrePrimos

/-! Throughout the common exact range the consecutive extremal functions
at lengths 45 and 46 differ on precisely two residue classes modulo 43. -/
namespace Erdos142OrderedSites
open Finset Erdos142Seven Erdos142NearDiagonal
set_option maxHeartbeats 1500000

theorem difference_45_46 {n : ℕ} (lo : 178 ≤ n) (hi : n ≤ 1893) :
    r 46 n-r 45 n=if n%43=4 ∨ n%43=5 then 1 else 0 := by
  rw [length_46.2.1 n lo (by omega),longest_band_at_45 (by omega) hi]
  split_ifs <;> omega

theorem difference_count_45_46 :
    ((Icc 178 1893).filter (fun n => r 46 n≠r 45 n)).card=78 ∧
    ((Icc 178 1893).filter (fun n => r 46 n=r 45 n)).card=1638 := by
  classical
  have eq (n : ℕ) (mem : n∈Icc 178 1893) : r 46 n≠r 45 n ↔ n%43=4 ∨ n%43=5 := by
    obtain ⟨lo,hi⟩:=mem_Icc.mp mem
    have val_:=difference_45_46 lo hi
    have monot:=Erdos142Adjacent.length_mono (k:=45) (by decide) n
    change r 45 n ≤ r 46 n at monot
    split_ifs at val_ <;> omega
  have diff :
      (Icc 178 1893).filter (fun n => r 46 n≠r 45 n)=(Icc 178 1893).filter (fun n => n%43=4 ∨ n%43=5) :=
    filter_congr fun n mem => eq n mem
  have same :
      (Icc 178 1893).filter (fun n => r 46 n=r 45 n)=(Icc 178 1893).filter (fun n => ¬(n%43=4 ∨ n%43=5)) := by
    apply filter_congr
    intro n mem
    have yes:=eq n mem
    tauto
  rw [diff,same]
  decide +kernel

#print axioms difference_45_46
#print axioms difference_count_45_46
end Erdos142OrderedSites
