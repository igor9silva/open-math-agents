import NucleosDosMaximosK1751269P00
import NucleosDosMaximosK1751269P01
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK1751269
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2809300800050000002000022 0x1100c0100500003081090000 30 [0x680b304a050512041060635a3,0x680b304a25a510001061620b3,0x680b304e050512040060635a3,0x680b304e05051204106063523,0x680b704a05051200106162473] := (split_completions 0x2809300800050000002000022 0x1100c0100500003081090000 30 [0x680b304a050512041060635a3,0x680b304a25a510001061620b3,0x680b304e050512040060635a3,0x680b304e05051204106063523,0x680b704a05051200106162473] 29 NucleosDosMaximosK1751269P00.certify NucleosDosMaximosK1751269P01.certify)
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=1751269) (large : 31≤A.card) :
    ∃ w∈([0x680b304a050512041060635a3,0x680b304a25a510001061620b3,0x680b304e050512040060635a3,0x680b304e05051204106063523,0x680b704a05051200106162473] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK1751269
