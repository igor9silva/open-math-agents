import QuarticRoster14
import QuarticRoster18
import CombineQuarticPages

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos142NewPages
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142SquareExamples Erdos142ClassOrbits

private theorem disjoint_rosters : Disjoint QuarticRoster14.models QuarticRoster18.models := by
  apply Finset.disjoint_left.mpr
  intro A ha hb
  obtain ⟨_, _, _, _, _, e⟩ := QuarticRoster14.sound A ha
  obtain ⟨_, _, _, _, _, f⟩ := QuarticRoster18.sound A hb
  omega

/-- Fourteen distinct normalized placements occur on these two pages. -/
theorem fourteen_distinct : (QuarticRoster14.models ∪ QuarticRoster18.models).card = 14 := by
  rw [card_union_of_disjoint disjoint_rosters, QuarticRoster14.count, QuarticRoster18.count]

theorem placements_properties (A : Finset G)
    (h : A ∈ QuarticRoster14.models ∪ QuarticRoster18.models) :
    A ∈ family univ ∧ (normalizedAt 14 A ∨ normalizedAt 18 A) := by
  rcases mem_union.mp h with h | h
  · exact ⟨@QuarticRoster14.known A h, Or.inl (QuarticRoster14.sound A h)⟩
  · exact ⟨@QuarticRoster18.known A h, Or.inr (QuarticRoster18.sound A h)⟩

#print axioms fourteen_distinct
#print axioms placements_properties
end Erdos142NewPages
