import CortesPrimo23Linhas6e14
import CortesPrimo23Linhas7e14
import CortesPrimo23Linhas7e15
import CortesPrimo23Linhas10e10
import CortesPrimo23Linhas10e11
import CortesPrimo23Linhas11e11
import EscolhaDaJanela

/-! Short row-window witnesses, with explicit progression certificates
only for placements to which the geometric argument does not apply. -/
namespace Erdos142DomainProof.W23
set_option maxHeartbeats 0
set_option maxRecDepth 150000
private def windows : List (ℕ×ℕ) := [(0,0),(10,12),(2,6),(10,14),(4,8),(3,7)]

private def exceptions : List ℕ := [152,175,176,240,241,264]
private theorem geometry : ∀ a b : Fin 23,a.val ≤ b.val →
    windowTest 23 12 8 a.val b.val windows=true ∨ a.val*23+b.val∈exceptions := by decide +kernel

theorem covered {a b : ℕ} (sorted : a≤b) (high : b<23) :
    (∃ v u,GoodWindow 23 12 8 a b v u) ∨ ¬survives 23 509 (rowFamily 23 11 a b) := by
  have al : a<23 := sorted.trans_lt high
  rcases geometry ⟨a,al⟩ ⟨b,high⟩ sorted with window|other
  · exact Or.inl (choose_window window)
  · right
    change a*23+b∈exceptions at other
    simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with h|h|h|h|h|h
    · have ha : a=6 := by omega
      have hb : b=14 := by omega
      subst a b
      exact CortesPrimo23Linhas6e14.ruled_out
    · have ha : a=7 := by omega
      have hb : b=14 := by omega
      subst a b
      exact CortesPrimo23Linhas7e14.ruled_out
    · have ha : a=7 := by omega
      have hb : b=15 := by omega
      subst a b
      exact CortesPrimo23Linhas7e15.ruled_out
    · have ha : a=10 := by omega
      have hb : b=10 := by omega
      subst a b
      exact CortesPrimo23Linhas10e10.ruled_out
    · have ha : a=10 := by omega
      have hb : b=11 := by omega
      subst a b
      exact CortesPrimo23Linhas10e11.ruled_out
    · have ha : a=11 := by omega
      have hb : b=11 := by omega
      subst a b
      exact CortesPrimo23Linhas11e11.ruled_out

#print axioms covered
end Erdos142DomainProof.W23
