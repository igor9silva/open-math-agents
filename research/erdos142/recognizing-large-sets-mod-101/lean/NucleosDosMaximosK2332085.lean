import NucleosDosMaximosK2332085P00
import NucleosDosMaximosK2332085P01
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK2332085
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x818180100050001082000002 0x2101240800500002001090020 30 [0xc181801112d00cd0da806e42,0xc181801112d00cd1da806c42] := (split_completions 0x818180100050001082000002 0x2101240800500002001090020 30 [0xc181801112d00cd0da806e42,0xc181801112d00cd1da806c42] 86 NucleosDosMaximosK2332085P00.certify NucleosDosMaximosK2332085P01.certify)
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=2332085) (large : 31≤A.card) :
    ∃ w∈([0xc181801112d00cd0da806e42,0xc181801112d00cd1da806c42] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK2332085
