import NucleosDosMaximosK1702345P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK1702345
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2009380900100002002000022 0x910040000450001081090000 30 [0x12209b90d32380002026a009a3] := NucleosDosMaximosK1702345P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=1702345) (large : 31≤A.card) :
    ∃ w∈([0x12209b90d32380002026a009a3] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK1702345
