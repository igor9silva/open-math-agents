import OpcoesDeUmTracoReal
import QuedasDeDuasUnidades
import CertificadosDePassos

/-! Finite tests for actual row traces. An affordable trace has at most
three adjacent drops of size two, so the remaining entries can be tested
against the column at the start of the stretch. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def flatGate (p A : ℕ) : Bool := (traceOptions p A A A []).all fun cs =>
  decide (3 < (dropsTwo A (fun i => cs[i]!)).card) || cs.all (fun c => c == cs[0]!)

theorem flat_gate_sound {p N u A : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 3 ≤ p) (pos : 0 < A) (space : p*(p-1) ≤ N) (fits : (u+A)*p ≤ N)
    (hit : hits p N H) (budget : H.card ≤ p+1) (run : SingletonRun p u A H col)
    (gate : flatGate p A=true) : ∀ i, i<A → col i=col 0 := by
  let cs := (List.range A).map col
  have here : cs∈traceOptions p A A A [] :=
    real_trace_option (by omega) fits hit run (by intro x impossible;omega)
  have column (i : ℕ) (iA : i<A) : cs[i]! = col i := by
    rw [getElem!_pos cs i (by simpa [cs] using iA)];simp [cs]
  have eq : dropsTwo A (fun i => cs[i]!)=dropsTwo A col := by
    ext i
    simp only [dropsTwo,mem_filter,mem_range]
    constructor <;> rintro ⟨hi,drop⟩ <;> refine ⟨hi,?_⟩
    · simpa only [column i (by omega),column (i+1) (by omega)] using drop
    · simpa only [column i (by omega),column (i+1) (by omega)] using drop
  have cheap := at_most_three_twos pp space fits hit budget run
  have test := List.all_eq_true.mp gate cs here
  rw [eq,decide_eq_false (by omega),Bool.false_or] at test
  intro i iA
  have inside : col i∈cs := List.mem_map.mpr ⟨i,List.mem_range.mpr iA,rfl⟩
  have value := beq_iff_eq.mp (List.all_eq_true.mp test (col i) inside)
  simpa only [column 0 pos] using value

#print axioms flat_gate_sound
end Erdos142DomainProof
