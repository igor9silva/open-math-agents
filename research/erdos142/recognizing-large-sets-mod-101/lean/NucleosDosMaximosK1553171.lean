import NucleosDosMaximosK1553171P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK1553171
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x20190c0100010000003010002 0x900300800540003080080020 30 [0x361b0e0171030400563530802,0x361b0e0171034400563510802] := NucleosDosMaximosK1553171P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=1553171) (large : 31≤A.card) :
    ∃ w∈([0x361b0e0171030400563530802,0x361b0e0171034400563510802] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK1553171
