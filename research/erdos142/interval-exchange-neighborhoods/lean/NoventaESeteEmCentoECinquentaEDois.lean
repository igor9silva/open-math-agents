import Seven

/-! Take MBMMurad's public 96-point subset of [1,150], shift it by two
and add 1. Bit x denotes the actual integer x. The certificate uses the
formal-conjectures maximum and the AP equivalence from Anderson's Seven. -/
namespace Erdos142IntervalExtensions
open Finset Erdos142Seven

def original : ℕ := 2670332511368934162036917896306106229683895790
def mask : ℕ := 2 + 4*original
def witness : Finset ℕ := (Icc 1 152).filter fun x => mask.testBit x

private theorem size : witness.card = 97 := by decide +kernel
private theorem no_six : ∀ a : Fin 153, ∀ d : Fin 31, 0<d.val →
    ¬ ∀ i : Fin 6, mask.testBit (a.val+i.val*d.val)=true := by decide +kernel

theorem ninetyseven : 97 ≤ r 6 152 := by
  have sub : witness ⊆ Icc 1 152 := filter_subset _ _
  have free : (witness : Set ℕ).IsAPOfLengthFree (6 : ℕ) := by
    apply (free_iff (by decide : 1 < 6) _).mpr
    intro a d pos all
    have start := (mem_Icc.mp (sub (all 0 (by decide)))).1
    have last := (mem_Icc.mp (sub (all 5 (by decide)))).2
    simp only [zero_mul,add_zero] at start
    refine no_six ⟨a,by omega⟩ ⟨d,by omega⟩ pos ?_
    intro i
    exact (mem_filter.mp (all i.val i.isLt)).2
  rw [←size]
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨witness,sub,free,rfl⟩
  refine ⟨(Icc 1 152 : Finset ℕ).card, ?_⟩
  rintro _ ⟨T,t,_,rfl⟩
  exact card_le_card t

#print axioms ninetyseven
end Erdos142IntervalExtensions
