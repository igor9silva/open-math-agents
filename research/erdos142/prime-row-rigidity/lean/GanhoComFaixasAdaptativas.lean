import DistanciasAdaptativasNasFaixas
import GuardasSeparadas
import ReuneAsFaixas

namespace Erdos142Adaptive
open Finset Erdos142ManyCenters Erdos142Seven
set_option maxHeartbeats 2500000

theorem adaptive_gain {p k j s m D Q h E : ℕ} {label : ℕ → ℕ} (prime : p.Prime) (pk : p ≤ k)
    (grp : Grouping p Q label)
    (jp : j < p) (ms : m ≤ s) (sp : s+2 ≤ p) (wide : D^2 ≤ s)
    (area : m*(8*s) ≤ j) (smallSteps : 1 ≤ D) (forward : m*p ≤ s*(D+1))
    (hp : h < p) (room : 2*h*Q ≤ p-1-s)
    (size : s+(labels p label).card+E*Q < 4*s) (mix : Q*p^3 < (E+1)*s*h^2) :
    (k-1)*(p-1)+m ≤ r k (top p k j) := by
  classical
  have s1 := (Nat.one_le_pow 2 D smallSteps).trans wide
  have localD (v : ℕ) (vm : v < m) : Nonempty (LocalSites p k j (k-1-v) (v*(8*s)) s) := by
    let left := v*(8*s)
    let c := k-1-v
    have cols : left+8*s ≤ j := by
      have z := Nat.mul_le_mul_right (8*s) (show v+1 ≤ m by omega)
      rw [Nat.succ_mul] at z
      exact z.trans area
    have Bsize : (band left s).card=4*s := by simp only [band,Nat.card_Icc]; omega
    obtain ⟨dist,fits,all⟩ := band_distances prime grp hp sp room (band left s)
      (fun b hb => by obtain ⟨lo,hi⟩ := mem_Icc.mp hb; omega) (by rwa [Bsize]) mix
    apply guards_local_sites (c:=c) pk jp (by dsimp [c]; omega) (Nat.sub_le _ _) wide cols _ dist fits all smallSteps
    have ar := congrArg (·*p) (Nat.sub_add_cancel (show v ≤ k-1 by omega))
    simp only [Nat.add_mul] at ar
    have first := Nat.mul_le_mul_right p (show v+1 ≤ m by omega)
    rw [Nat.succ_mul] at first
    dsimp only [top,c]
    omega
  exact improves prime pk jp (by omega) (assemble pk jp ms sp s1 area localD).some

#print axioms adaptive_gain
end Erdos142Adaptive
