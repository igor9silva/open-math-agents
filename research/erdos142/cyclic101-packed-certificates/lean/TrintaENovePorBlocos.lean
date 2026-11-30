import TodasAsPalavrasMinimas
import LimitesBloco40P000
import LimitesBloco40P001
import LimitesBloco40P002
import LimitesBloco40P003
import LimitesBloco40P004
import LimitesBloco40P005
import LimitesBloco40P006
import LimitesBloco40P007
import LimitesBloco40P008
import LimitesBloco40P009
import LimitesBloco40P010
import LimitesBloco40P011
import LimitesBloco40P012
import LimitesBloco40P013
import LimitesBloco40P014
import LimitesBloco40P015
import LimitesBloco40P018
import LimitesBloco40P019
import LimitesBloco40P020
import LimitesBloco40P021
import LimitesBloco40P022
import LimitesBloco40P025
namespace Erdos142FastCyclic
open Erdos142QuarterForest
open Finset Erdos142QuarterAtlas Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 180000
set_option maxHeartbeats 3200000
theorem all_covers40 (p : Fin 128) :
    ∃ g : Exclusion 39 22 18 p.val, bitmap12 p.val &&& g.mask=bitmap12 p.val := by
  obtain ⟨p,hp⟩:=p
  change ∃ g : Exclusion 39 22 18 p, bitmap12 p &&& g.mask=bitmap12 p
  interval_cases p
  · exact ⟨guard40P0,covers40P0⟩
  · exact ⟨guard40P1,covers40P1⟩
  · exact ⟨guard40P2,covers40P2⟩
  · exact ⟨guard40P3,covers40P3⟩
  · exact ⟨guard40P4,covers40P4⟩
  · exact ⟨guard40P5,covers40P5⟩
  · exact ⟨guard40P6,covers40P6⟩
  · exact ⟨guard40P7,covers40P7⟩
  · exact ⟨guard40P8,covers40P8⟩
  · exact ⟨guard40P9,covers40P9⟩
  · exact ⟨guard40P10,covers40P10⟩
  · exact ⟨guard40P11,covers40P11⟩
  · exact ⟨guard40P12,covers40P12⟩
  · exact ⟨guard40P13,covers40P13⟩
  · exact ⟨guard40P14,covers40P14⟩
  · exact ⟨guard40P15,covers40P15⟩
  · exact ⟨.empty _ _ _ 16,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 17,by decide +kernel⟩
  · exact ⟨guard40P18,covers40P18⟩
  · exact ⟨guard40P19,covers40P19⟩
  · exact ⟨guard40P20,covers40P20⟩
  · exact ⟨guard40P21,covers40P21⟩
  · exact ⟨guard40P22,covers40P22⟩
  · exact ⟨.empty _ _ _ 23,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 24,by decide +kernel⟩
  · exact ⟨guard40P25,covers40P25⟩
  · exact ⟨.empty _ _ _ 26,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 27,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 28,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 29,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 30,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 31,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 32,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 33,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 34,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 35,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 36,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 37,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 38,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 39,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 40,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 41,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 42,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 43,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 44,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 45,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 46,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 47,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 48,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 49,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 50,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 51,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 52,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 53,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 54,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 55,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 56,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 57,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 58,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 59,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 60,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 61,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 62,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 63,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 64,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 65,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 66,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 67,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 68,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 69,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 70,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 71,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 72,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 73,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 74,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 75,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 76,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 77,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 78,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 79,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 80,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 81,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 82,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 83,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 84,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 85,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 86,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 87,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 88,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 89,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 90,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 91,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 92,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 93,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 94,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 95,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 96,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 97,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 98,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 99,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 100,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 101,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 102,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 103,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 104,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 105,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 106,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 107,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 108,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 109,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 110,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 111,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 112,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 113,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 114,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 115,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 116,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 117,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 118,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 119,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 120,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 121,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 122,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 123,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 124,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 125,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 126,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 127,by decide +kernel⟩
theorem global_le_thirty_nine (A : Finset G) (safe : Free A) : A.card≤39 := by
  by_contra! large
  obtain ⟨U,sub,sz⟩:=Finset.exists_subset_card_eq (show 40≤A.card by omega)
  have uf : Free U := by
    intro a d nz bad;exact safe a d nz ⟨sub bad.1,sub bad.2.1,sub bad.2.2.1,sub bad.2.2.2⟩
  obtain ⟨V,vc,vf,vh,vq⟩:=reduce_forty U sz uf
  obtain ⟨B,bc,bf,bh,bq,minimal⟩:=normalize V vc vf vh vq
  have hit:=inTab12 B bf bq minimal
  have small:=word_bounded B
  let p:=quarterWord B/2^18
  have limit : p<128 := by dsimp [p];omega
  obtain ⟨guard,hguard⟩:=all_covers40 ⟨p,limit⟩
  have end_:=covered_exclusion guard hguard B bf rfl hit
  omega
#print axioms global_le_thirty_nine
end Erdos142FastCyclic
