import NucleosDosMaximosK2238971P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK2238971
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2810100900110000080010022 0x1092c0000440003003080000 30 [0x128701309401162504803390e2] := NucleosDosMaximosK2238971P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=2238971) (large : 31≤A.card) :
    ∃ w∈([0x128701309401162504803390e2] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK2238971
