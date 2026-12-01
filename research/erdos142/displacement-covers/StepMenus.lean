import FixedDisplacements

namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison ParallelTriples.TwoRows
set_option maxHeartbeats 0

theorem local_criterion {s d : ℕ} (pos : 0<s) : Free (six s d) ↔ ¬resonant s d := by
  have eq (x : ℕ) : x∈six s d ↔ occupied s d x := by simp [six,occupied]
  constructor
  · intro safe h
    obtain ⟨a,t,p,h0,h1,h2,h3⟩ := (four_iff _ _ pos).mpr h
    exact safe a t p ⟨(eq _).2 h0,(eq _).2 h1,(eq _).2 h2,(eq _).2 h3⟩
  · intro ok a t p hit
    exact ok ((four_iff _ _ pos).mp ⟨a,t,p,(eq _).1 hit.1,(eq _).1 hit.2.1,
      (eq _).1 hit.2.2.1,(eq _).1 hit.2.2.2⟩)

def legal (S : Finset ℕ) := ∀ d : ℕ, 0<d → ∃ s∈S, 0<s ∧ Free (six s d)

theorem necessary_steps {S : Finset ℕ} (small : ∀ s∈S,s≤4) (good : legal S) :
    1∈S ∧ 3∈S ∧ 4∈S := by
  obtain ⟨a,ma,pa,ha⟩ := good 6 (by decide)
  obtain ⟨b,mb,pb,hb⟩ := good 2 (by decide)
  obtain ⟨c,mc,pc,hc⟩ := good 3 (by decide)
  have na := (local_criterion pa).mp ha
  have nb := (local_criterion pb).mp hb
  have nc := (local_criterion pc).mp hc
  unfold resonant at na nb nc
  have xa := small _ ma;have xb := small _ mb;have xc := small _ mc
  exact ⟨by rwa [←show a=1 by omega],by rwa [←show b=3 by omega],by rwa [←show c=4 by omega]⟩

theorem two_steps : legal {1,5} := by
  intro d hd
  by_cases near : d≤4
  · exact ⟨5,by simp,by decide,(local_criterion (by decide : 0<5)).mpr (by unfold resonant;omega)⟩
  · exact ⟨1,by simp,by decide,(local_criterion (by decide : 0<1)).mpr (by unfold resonant;omega)⟩

#print axioms local_criterion
#print axioms necessary_steps
#print axioms two_steps
end ParallelTriples.Patterns
