import NucleosDosMaximosK1373383P00
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK1373383
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2009100000040003003010022 0x9102c0900510000080080000 30 [0x160895084590c000350371c023,0x162891004182c802b123714023,0x162895004512c000350371c023,0x162895004582c000350371c023,0x162895004590c000350371c023] := NucleosDosMaximosK1373383P00.certify
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=1373383) (large : 31≤A.card) :
    ∃ w∈([0x160895084590c000350371c023,0x162891004182c802b123714023,0x162895004512c000350371c023,0x162895004582c000350371c023,0x162895004590c000350371c023] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK1373383
