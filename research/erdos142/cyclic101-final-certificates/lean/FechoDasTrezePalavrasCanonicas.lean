import NucleosDosMaximosK1702345
import NucleosDosMaximosK3758931
import NucleosDosMaximosK1279737
import NucleosDosMaximosK1373383
import NucleosDosMaximosK1553171
import NucleosDosMaximosK1751269
import NucleosDosMaximosK2238971
import NucleosDosMaximosK2332085
import NucleosDosMaximosK187211
import NucleosDosMaximosK191315
import NucleosDosMaximosK449291
import NucleosDosMaximosK577415
import NucleosDosMaximosK1481521
import CodigosCanonicosDasDezesseis
import AlternativasASeteMarcas101
namespace FechoDasTrezePalavrasCanonicas
open Finset Erdos142Reduction Erdos142AffineNormal Erdos142DefiningSets Erdos142SquareExamples
open Erdos142QuarterAtlas Erdos142ClassOrbits Erdos142Classes Erdos142ClosedFamily
set_option maxHeartbeats 0
set_option maxRecDepth 220000
private def word (j : Fin 13) := ([1702345,3758931,1279737,1373383,1553171,1751269,2238971,2332085,187211,191315,449291,577415,1481521] : List ℕ).getD j.val 0
private def output (j : Fin 13) := ([
  [0x12209b90d32380002026a009a3],
  [0x82932e1981820812292914822,0x82b12e1981820812292914822],
  [0xd81d1c00201108d1440d46823],
  [0x160895084590c000350371c023,0x162891004182c802b123714023,0x162895004512c000350371c023,0x162895004582c000350371c023,0x162895004590c000350371c023],
  [0x361b0e0171030400563530802,0x361b0e0171034400563510802],
  [0x680b304a050512041060635a3,0x680b304a25a510001061620b3,0x680b304e050512040060635a3,0x680b304e05051204106063523,0x680b704a05051200106162473],
  [0x128701309401162504803390e2],
  [0xc181801112d00cd0da806e42,0xc181801112d00cd1da806c42],
  [0x20844c91013438a01a91c2e2,0x20844c95013438a01a91c262,0x28844c91011438a01a91c2e2,0x28844c91013438a01a9142e2,0x28844c95011438a01a91c262],
  [0x1303a456904091882b28112022,0x1b03a456904091892a08112022],
  [0x8e448d0013438a80b9142c2,0x8e44ad0013438a80b8142c2,0x28e448d0013438a00b9142c2,0x28e44ad0013038a80b8142c2,0x28e44ad0013438a00b8142c2],
  [0x483729148c0807628e14602],
  [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a]] : List (List ℕ)).getD j.val []
private theorem labelCoverage : ∀ w∈knownLabels,∃ j : Fin 13,word j=w := by decide +kernel
private def entries : List Witness := [
  ⟨0x12209b90d32380002026a009a3,9,58,64⟩,
  ⟨0x82932e1981820812292914822,3,79,78⟩,
  ⟨0x82b12e1981820812292914822,4,79,78⟩,
  ⟨0xd81d1c00201108d1440d46823,12,59,84⟩,
  ⟨0x160895084590c000350371c023,9,61,54⟩,
  ⟨0x162891004182c802b123714023,10,68,87⟩,
  ⟨0x162895004512c000350371c023,3,34,80⟩,
  ⟨0x162895004582c000350371c023,4,34,80⟩,
  ⟨0x162895004590c000350371c023,5,34,80⟩,
  ⟨0x361b0e0171030400563530802,0,67,1⟩,
  ⟨0x361b0e0171034400563510802,1,67,1⟩,
  ⟨0x680b304a050512041060635a3,4,94,54⟩,
  ⟨0x680b304a25a510001061620b3,10,47,7⟩,
  ⟨0x680b304e050512040060635a3,5,94,54⟩,
  ⟨0x680b304e05051204106063523,3,94,54⟩,
  ⟨0x680b704a05051200106162473,10,37,32⟩,
  ⟨0x128701309401162504803390e2,13,54,100⟩,
  ⟨0xc181801112d00cd0da806e42,2,72,60⟩,
  ⟨0xc181801112d00cd1da806c42,8,30,64⟩,
  ⟨0x20844c91013438a01a91c2e2,5,36,25⟩,
  ⟨0x20844c95013438a01a91c262,3,36,25⟩,
  ⟨0x28844c91011438a01a91c2e2,7,23,45⟩,
  ⟨0x28844c91013438a01a9142e2,9,23,45⟩,
  ⟨0x28844c95011438a01a91c262,2,35,15⟩,
  ⟨0x1303a456904091882b28112022,15,87,87⟩,
  ⟨0x1b03a456904091892a08112022,14,87,87⟩,
  ⟨0x8e448d0013438a80b9142c2,8,34,68⟩,
  ⟨0x8e44ad0013438a80b8142c2,7,34,68⟩,
  ⟨0x28e448d0013438a00b9142c2,4,62,56⟩,
  ⟨0x28e44ad0013038a80b8142c2,9,34,68⟩,
  ⟨0x28e44ad0013438a00b8142c2,5,62,56⟩,
  ⟨0x483729148c0807628e14602,1,54,27⟩,
  ⟨0x1a9b05190603089024350204b,6,91,40⟩,
  ⟨0x1a9b07190683089820350004a,11,60,1⟩]
private theorem genuine : ∀ e∈entries,e.slope≠0 ∧ moved (representative e.index) e.slope e.shift=decoded e.word := by decide +kernel
private theorem listed : ∀ j : Fin 13,∀ w∈output j,∃ e∈entries,e.word=w := by decide +kernel
private theorem recordedLabels : ∀ e∈entries,quarterWord (decoded e.word)∈knownLabels := by decide +kernel
private theorem close_case (j : Fin 13) (A : Finset G) (safe : Free A)
    (large : 31≤A.card) (bits : quarterWord A=word j) : ∃ w∈output j,A=decoded w := by
  fin_cases j
  · exact NucleosDosMaximosK1702345.classify A safe bits large
  · exact NucleosDosMaximosK3758931.classify A safe bits large
  · exact NucleosDosMaximosK1279737.classify A safe bits large
  · exact NucleosDosMaximosK1373383.classify A safe bits large
  · exact NucleosDosMaximosK1553171.classify A safe bits large
  · exact NucleosDosMaximosK1751269.classify A safe bits large
  · exact NucleosDosMaximosK2238971.classify A safe bits large
  · exact NucleosDosMaximosK2332085.classify A safe bits large
  · exact NucleosDosMaximosK187211.classify A safe bits large
  · exact NucleosDosMaximosK191315.classify A safe bits large
  · exact NucleosDosMaximosK449291.classify A safe bits large
  · exact NucleosDosMaximosK577415.classify A safe bits large
  · exact NucleosDosMaximosK1481521.classify A safe bits large
theorem all_completions {A : Finset G} (safe : Free A) (large : 31≤A.card)
    (bits : quarterWord A∈knownLabels) : A∈family univ := by
  obtain ⟨j,hj⟩:=labelCoverage _ bits
  obtain ⟨w,hw,rfl⟩:=close_case j A safe large hj.symm
  obtain ⟨e,he,rfl⟩:=listed j w hw
  have g:=genuine e he
  exact witness_member g.1 g.2
def labelledSets : Finset (Finset G) := (entries.map (fun e => decoded e.word)).toFinset
theorem thirty_four : labelledSets.card=34 := by decide +kernel
theorem exact_slice (A : Finset G) : A∈labelledSets ↔ Free A ∧ 31≤A.card ∧ quarterWord A∈knownLabels := by
  constructor
  · intro present
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp present)
    obtain ⟨nz,eq⟩:=genuine e he
    have safe:=moved_free (Erdos142Classes.free e.index) e.slope e.shift nz
    have sz:=(moved_size (representative e.index) e.slope e.shift nz).trans (size e.index)
    exact ⟨eq ▸ safe,eq ▸ sz.ge,recordedLabels e he⟩
  · rintro ⟨safe,large,bits⟩
    obtain ⟨j,hj⟩:=labelCoverage _ bits
    obtain ⟨w,hw,rfl⟩:=close_case j A safe large hj.symm
    obtain ⟨e,he,rfl⟩:=listed j w hw
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
theorem labels_recognize {A : Finset G} (safe : Free A) (large : 31≤A.card) (best : Canonical A) :
    A∈family univ ↔ quarterWord A∈knownLabels := ⟨fun h => (known_occupancies best h).2.2.2.2,all_completions safe large⟩
theorem full_classification_iff_quartic_coverage : (∀ A : Finset G,A.card=31 → Free A → A∈family univ) ↔
    ∀ B : Finset G,B.card=31 → Free B → Canonical B → quarterWord B∈knownLabels := by
  constructor
  · intro cl B sz sf best
    exact (labels_recognize sf sz.ge best).mp (cl B sz sf)
  · intro labels
    apply normal_iff_complete.mp
    intro B sz sf best _ _ _ _
    exact (labels_recognize sf sz.ge best).mpr (labels B sz sf best)
#print axioms all_completions
#print axioms thirty_four
#print axioms exact_slice
#print axioms labels_recognize
#print axioms full_classification_iff_quartic_coverage
end FechoDasTrezePalavrasCanonicas
