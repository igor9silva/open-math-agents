import AlternativasASeteMarcas101
namespace Erdos142DefiningSets
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits
open Erdos142SquareExamples Erdos142QuarterAtlas Erdos142AffineNormal Erdos142DefiningSets
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def repWord (i : Fin 16) := ([0x9a8016a74412b06e587,0x9a801ca74412b06e587,0xa2a4760ed08266c2343,0x42c59c6802a716e014d1,0x42c59c6c00a716e014d1,0x42c59c6c02a616e014d1,0x704502906416e24e41b7,0x826a0368c5016629c347,0x826a0768c50166294347,0x8a6a036845016629c347,0x8a6a0368e5012621c347,0xa0056e150152e285c517,0xd8396a210b12e1116047,0x125619091b44c3448ac45,0x15941d220803972e41703,0x15941d220813b60e41703] : List ℕ).getD i.val 0
theorem rep_decode : ∀ i,decoded (repWord i)=representative i := by decide +kernel
end Erdos142DefiningSets
