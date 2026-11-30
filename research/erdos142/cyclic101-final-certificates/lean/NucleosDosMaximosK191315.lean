import NucleosDosMaximosK191315P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK191315
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2018040900010002000010022 0x901380000540001083080000 30 [0x1303a456904091882b28112022,0x1b03a456904091892a08112022] := NucleosDosMaximosK191315P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=191315) (large : 31≤A.card) :
    ∃ w∈([0x1303a456904091882b28112022,0x1b03a456904091892a08112022] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK191315
