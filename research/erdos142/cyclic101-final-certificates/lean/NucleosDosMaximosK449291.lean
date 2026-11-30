import NucleosDosMaximosK449291P00
import NucleosDosMaximosK449291P01
import NucleosDosMaximosK449291P02
import ExtensoesComPalavraExata101
namespace NucleosDosMaximosK449291
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x8040900110002003010002 0x2911380000440001080080020 30 [0x8e448d0013438a80b9142c2,0x8e44ad0013438a80b8142c2,0x28e448d0013438a00b9142c2,0x28e44ad0013038a80b8142c2,0x28e44ad0013438a00b8142c2] := (split_completions 0x8040900110002003010002 0x2911380000440001080080020 30 [0x8e448d0013438a80b9142c2,0x8e44ad0013438a80b8142c2,0x28e448d0013438a00b9142c2,0x28e44ad0013038a80b8142c2,0x28e44ad0013438a00b8142c2] 8 NucleosDosMaximosK449291P00.certify (split_completions 0x8040900110002003010002 0x2911380000440001080080120 30 [0x8e448d0013438a80b9142c2,0x8e44ad0013438a80b8142c2,0x28e448d0013438a00b9142c2,0x28e44ad0013038a80b8142c2,0x28e44ad0013438a00b8142c2] 44 NucleosDosMaximosK449291P01.certify NucleosDosMaximosK449291P02.certify))
theorem classify (A : Finset G) (safe : Free A) (word : quarterWord A=449291) (large : 31≤A.card) :
    ∃ w∈([0x8e448d0013438a80b9142c2,0x8e44ad0013438a80b8142c2,0x28e448d0013438a00b9142c2,0x28e44ad0013038a80b8142c2,0x28e44ad0013438a00b8142c2] : List ℕ),A=decoded w := quarter_completions root (by decide +kernel) safe word (by omega)
#print axioms classify
end NucleosDosMaximosK449291
