import NucleosDosMaximosK3758931P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK3758931
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x112c0900000002082010022 0x2908100000550001001080000 30 [0x82932e1981820812292914822,0x82b12e1981820812292914822] := NucleosDosMaximosK3758931P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=3758931) (large : 31≤A.card) :
    ∃ w∈([0x82932e1981820812292914822,0x82b12e1981820812292914822] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK3758931
