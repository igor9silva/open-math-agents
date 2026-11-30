import ContencaoDeTreze101
import RigidezQuarticaQ830383
import RigidezQuarticaQ1506083
import RigidezQuarticaQ1676763
import RigidezQuarticaQ1702345
import RigidezQuarticaQ1879453
import RigidezQuarticaQ2312155
import RigidezQuarticaQ2313179
import RigidezQuarticaQ2928029
import RigidezQuarticaQ3369275
import RigidezQuarticaQ3452345
import RigidezQuarticaQ3758931
import RigidezQuarticaQ4807531
import RigidezQuarticaQ5674699
namespace Erdos142QuarticRigidity
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 250000
def starts : List ℕ := [830383,1506083,1676763,1702345,1879453,2312155,2313179,2928029,3369275,3452345,3758931,4807531,5674699]
def solutions : ℕ → List ℕ
  | 830383 => RigidezQuarticaQ830383.solutions
  | 1506083 => RigidezQuarticaQ1506083.solutions
  | 1676763 => RigidezQuarticaQ1676763.solutions
  | 1702345 => RigidezQuarticaQ1702345.solutions
  | 1879453 => RigidezQuarticaQ1879453.solutions
  | 2312155 => RigidezQuarticaQ2312155.solutions
  | 2313179 => RigidezQuarticaQ2313179.solutions
  | 2928029 => RigidezQuarticaQ2928029.solutions
  | 3369275 => RigidezQuarticaQ3369275.solutions
  | 3452345 => RigidezQuarticaQ3452345.solutions
  | 3758931 => RigidezQuarticaQ3758931.solutions
  | 4807531 => RigidezQuarticaQ4807531.solutions
  | 5674699 => RigidezQuarticaQ5674699.solutions
  | _ => []
private theorem coreFacts : ∀ w∈starts,quarterWord (core w)=w ∧ core w⊆quarter ∧ (core w).card=13 := by decide +kernel
private theorem witnesses : ∀ w∈starts,∀ c∈solutions w,clean c ∧ core w⊆decoded c ∧ (decoded c).card=31 := by decide +kernel
theorem classify_word {w : ℕ} (hw : w∈starts) (A : Finset G) (safe : Free A)
    (word : quarterWord A=w) (large : 31≤A.card) : ∃ c∈solutions w,A=decoded c := by
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact RigidezQuarticaQ830383.classify A safe word large
  · exact RigidezQuarticaQ1506083.classify A safe word large
  · exact RigidezQuarticaQ1676763.classify A safe word large
  · exact RigidezQuarticaQ1702345.classify A safe word large
  · exact RigidezQuarticaQ1879453.classify A safe word large
  · exact RigidezQuarticaQ2312155.classify A safe word large
  · exact RigidezQuarticaQ2313179.classify A safe word large
  · exact RigidezQuarticaQ2928029.classify A safe word large
  · exact RigidezQuarticaQ3369275.classify A safe word large
  · exact RigidezQuarticaQ3452345.classify A safe word large
  · exact RigidezQuarticaQ3758931.classify A safe word large
  · exact RigidezQuarticaQ4807531.classify A safe word large
  · exact RigidezQuarticaQ5674699.classify A safe word large
/-- Every 4-AP-free set containing one of these thirteen cores and having at
least 31 points is exactly one of the listed 31-sets, and each listed set works. -/
theorem classify {w : ℕ} (hw : w∈starts) (A : Finset G) :
    (Free A ∧ core w⊆A ∧ 31≤A.card) ↔ ∃ c∈solutions w,A=decoded c := by
  constructor
  · rintro ⟨safe,sub,large⟩
    obtain ⟨corr,inq,sz⟩:=coreFacts w hw
    exact classify_word hw A safe (word_of_containment corr inq sz safe large sub) large
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨clean_,sub,size⟩:=witnesses w hw c hc
    exact ⟨decode_free clean_,sub,size.ge⟩
theorem exact_counts : starts.length=13 ∧ (starts.flatMap solutions).Nodup ∧
    (starts.flatMap solutions).length=14 ∧ (solutions 3758931).length=2 ∧
    ∀ w∈starts,w≠3758931 → (solutions w).length=1 := by decide +kernel
#print axioms classify
#print axioms exact_counts
end Erdos142QuarticRigidity
