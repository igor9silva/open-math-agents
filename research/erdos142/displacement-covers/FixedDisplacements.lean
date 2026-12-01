import FrequentPatterns
import TwoRows

/-! No finite list of positive offsets suffices to suppress all paired
triples at steps 1 through 4 by a purely local exclusion argument. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison ParallelTriples.TwoRows
set_option maxHeartbeats 0

def six (s d : ℕ) : Finset ℕ := {0,s,2*s,d,d+s,d+2*s}

private theorem members (s d x : ℕ) : x∈six s d ↔ occupied s d x := by
  simp [six,occupied]

def activeStep (d : ℕ) : ℕ := if 5≤d then 1 else if d=3 then 4 else 3

theorem admissible {d : ℕ} (pos : 0<d) :
    1 ≤ activeStep d ∧ activeStep d ≤ 4 ∧ Free (six (activeStep d) d) := by
  have limits : 1≤activeStep d ∧ activeStep d≤4 := by unfold activeStep; split_ifs <;> omega
  have allowed : ¬resonant (activeStep d) d := by unfold activeStep resonant; split_ifs <;> omega
  refine ⟨limits.1,limits.2,?_⟩
  intro a h step hit
  apply allowed
  exact (four_iff _ _ limits.1).mp ⟨a,h,step,(members ..).1 hit.1,(members ..).1 hit.2.1,
    (members ..).1 hit.2.2.1,(members ..).1 hit.2.2.2⟩

def paired (A : Finset ℕ) (s d : ℕ) := A.filter fun x =>
  x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A

theorem fixed_displacements (offsets : Finset ℕ) (pos : ∀ d∈offsets,0<d) :
    ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), A⊆Icc 1 N → Free A →
      ∃ B : Finset ℕ, B⊆Icc 1 N ∧ Free B ∧
        ∀ d∈offsets, ∃ s : ℕ, 1 ≤ s ∧ s ≤ 4 ∧ A.card ≤ (2*L+1)*(paired B s d).card+L := by
  let patterns := offsets.toList.map (fun d => six (activeStep d) d)
  have good : ∀ P∈patterns,Free P := by
    intro P h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    exact (admissible (pos d (mem_toList.mp hd))).2.2
  obtain ⟨L,works⟩ := simultaneous patterns good
  refine ⟨L,?_⟩
  intro N A bound free
  obtain ⟨B,hB,safe,copies⟩ := works N A bound free
  refine ⟨B,hB,safe,?_⟩
  intro d hd
  let s := activeStep d
  have present : six s d ∈ patterns := List.mem_map.mpr ⟨d,mem_toList.mpr hd,rfl⟩
  obtain ⟨X,pop,hit⟩ := copies _ present
  have sub : X ⊆ paired B s d := by
    intro x hx
    have copy := hit x hx
    apply mem_filter.mpr
    exact ⟨by simpa using copy 0 (by simp [six]),copy s (by simp [six]),copy (2*s) (by simp [six]),
      copy d (by simp [six]),by simpa [Nat.add_assoc] using copy (d+s) (by simp [six]),
      by simpa [Nat.add_assoc] using copy (d+2*s) (by simp [six])⟩
  obtain ⟨lo,hi,_⟩ := admissible (pos d hd)
  exact ⟨s,lo,hi,pop.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card sub)) L)⟩

#print axioms admissible
#print axioms fixed_displacements
end ParallelTriples.Patterns
