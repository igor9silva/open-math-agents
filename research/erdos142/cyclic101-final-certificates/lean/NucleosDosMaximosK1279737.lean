import NucleosDosMaximosK1279737P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK1279737
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x8191c0000110001000000022 0x2100200900440002083090000 30 [0xd81d1c00201108d1440d46823] := NucleosDosMaximosK1279737P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=1279737) (large : 31≤A.card) :
    ∃ w∈([0xd81d1c00201108d1440d46823] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK1279737
