import NucleosDosMaximosK1481521P00
import NucleosDosMaximosK1481521P01
import NucleosDosMaximosK1481521P02
import NucleosDosMaximosK1481521P03
import NucleosDosMaximosK1481521P04
import NucleosDosMaximosK1481521P05
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK1481521
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x819040900010000003000002 0x2100380000540003080090020 30 [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] := (split_completions 0x819040900010000003000002 0x2100380000540003080090020 30 [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] 64 NucleosDosMaximosK1481521P00.certify (split_completions 0x819040900010000003000002 0x2100380010540003080090020 30 [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] 86 NucleosDosMaximosK1481521P01.certify (split_completions 0x819040900010000003000002 0x2104380010540003080090020 30 [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] 65 NucleosDosMaximosK1481521P02.certify (split_completions 0x819040900010000003000002 0x2104380030540003080090020 30 [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] 90 NucleosDosMaximosK1481521P03.certify (split_completions 0x819040900010000003000002 0x2144380030540003080090020 30 [0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] 13 NucleosDosMaximosK1481521P04.certify NucleosDosMaximosK1481521P05.certify)))))
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=1481521) (large : 31≤A.card) :
    ∃ w∈([0x1a9b05190603089024350204b,0x1a9b07190683089820350004a] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK1481521
