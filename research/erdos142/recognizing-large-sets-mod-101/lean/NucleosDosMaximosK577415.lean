import NucleosDosMaximosK577415P00
import NucleosDosMaximosK577415P01
import NucleosDosMaximosK577415P02
import NucleosDosMaximosK577415P03
import NucleosDosMaximosK577415P04
import NucleosDosMaximosK577415P05
import NucleosDosMaximosK577415P06
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK577415
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x8340900040003000010002 0x2911080000510000083080020 30 [0x483729148c0807628e14602] := (split_completions 0x8340900040003000010002 0x2911080000510000083080020 30 [0x483729148c0807628e14602] 99 NucleosDosMaximosK577415P00.certify (split_completions 0x8340900040003000010002 0xa911080000510000083080020 30 [0x483729148c0807628e14602] 73 NucleosDosMaximosK577415P01.certify (split_completions 0x8340900040003000010002 0xa911082000510000083080020 30 [0x483729148c0807628e14602] 10 NucleosDosMaximosK577415P02.certify (split_completions 0x8340900040003000010002 0xa911082000510000083080420 30 [0x483729148c0807628e14602] 6 NucleosDosMaximosK577415P03.certify (split_completions 0x8340900040003000010002 0xa911082000510000083080460 30 [0x483729148c0807628e14602] 91 NucleosDosMaximosK577415P04.certify (split_completions 0x8340900040003000010002 0xa991082000510000083080460 30 [0x483729148c0807628e14602] 0 NucleosDosMaximosK577415P05.certify NucleosDosMaximosK577415P06.certify))))))
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=577415) (large : 31≤A.card) :
    ∃ w∈([0x483729148c0807628e14602] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK577415
