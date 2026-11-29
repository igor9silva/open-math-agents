import CandidatosDasFaixas
import ColunaForcadaNaJanela
import TamanhoDasJanelasMarcadas
import PlanuraDosTracosCurtos
import EscolhaDaJanela

/-! A short window of rows gives a contradiction whenever it has at most
one surplus mark and contains a sufficiently long, flat singleton block.
Explicit interval certificates cover any leftover placements. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142MixedPlateau
set_option maxHeartbeats 2400000

theorem maran_by_windows {p cap A : ℕ} (prime : p.Prime) (pp : 3≤p) (pos : 0<A) (kp : cap+1<p)
    (flat : flatGate p A=true) (two : ¬StepCover p A 2) (three : ¬StepCover p (cap+1) 3)
    (cover : ∀ {a b : ℕ}, a≤b → b<p →
      (∃ v u,GoodWindow p (cap+1) A a b v u) ∨ ¬survives p ((p-1)*p+3) (rowFamily p cap a b)) :
    w₂ p (p+2)=p*(p-1)+3 := by
  apply maran_of_allocations prime pp
  intro H a b fit hit count ab br quota
  rcases cover ab (by omega) with ⟨v,u,within,vu,last_,outside_,na,nb⟩|direct
  · have window_ := marked_budget quota v (cap+1)
    have small : (window p v (cap+1) H).card≤cap+1+1 := by
      unfold mark at window_
      split_ifs at window_ <;> omega
    have one (i : ℕ) (iA : i<A) : (rowHoles p (u+i) H).card=1 :=
      unmarked_single prime.pos (Nat.le_add_right ((p-1)*p) 3) hit quota
        (by omega) (by omega) (by omega)
    obtain ⟨col,run⟩ := singleton_run_choice one
    have room := (Nat.mul_le_mul_right p (show u+A≤p-1 by omega)).trans (Nat.le_add_right ((p-1)*p) 3)
    have equal_ := flat_gate_sound pp pos (by rw [mul_comm p];omega) room hit count.le run flat
    obtain ⟨c1,cp⟩ := run.columns 0 pos
    apply window_contradiction prime pp pos (by omega) kp within vu last_ c1 cp hit count.le small _ two three
    intro i hi
    rw [←equal_ i hi]
    exact run_site run hi
  · exact direct (row_family_covers prime pp fit hit count.le ab br quota (fun _ => three))

#print axioms maran_by_windows
end Erdos142DomainProof
