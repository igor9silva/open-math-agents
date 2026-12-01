import FiltroOnze101
import Reduce36
import Cover35P000
import Cover35P001
import Cover35P002
import Cover35P003
import Cover35P004
import Cover35P005
import Cover35P006
import Cover35P007
import Cover35P008
import Cover35P009
import Cover35P010
import Cover35P011
import Cover35P012
import Cover35P013
import Cover35P014
import Cover35P015
import Cover35P018
import Cover35P019
import Cover35P020
import Cover35P021
import Cover35P022
import Cover35P025
namespace Erdos142UpperThirtyFive
open Finset Erdos142PackedEleven Erdos142QuarterForest
open Erdos142QuarterAtlas Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
theorem allCovered (p : Fin 128) :
    ∃ g : Exclusion 35 20 18 p.val, bitmap11 p.val &&& g.mask=bitmap11 p.val := by
  obtain ⟨p,hp⟩:=p
  change ∃ g : Exclusion 35 20 18 p, bitmap11 p &&& g.mask=bitmap11 p
  interval_cases p
  · exact ⟨guard35P0,covers35P0⟩
  · exact ⟨guard35P1,covers35P1⟩
  · exact ⟨guard35P2,covers35P2⟩
  · exact ⟨guard35P3,covers35P3⟩
  · exact ⟨guard35P4,covers35P4⟩
  · exact ⟨guard35P5,covers35P5⟩
  · exact ⟨guard35P6,covers35P6⟩
  · exact ⟨guard35P7,covers35P7⟩
  · exact ⟨guard35P8,covers35P8⟩
  · exact ⟨guard35P9,covers35P9⟩
  · exact ⟨guard35P10,covers35P10⟩
  · exact ⟨guard35P11,covers35P11⟩
  · exact ⟨guard35P12,covers35P12⟩
  · exact ⟨guard35P13,covers35P13⟩
  · exact ⟨guard35P14,covers35P14⟩
  · exact ⟨guard35P15,covers35P15⟩
  · exact ⟨.empty _ _ _ 16,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 17,by decide +kernel⟩
  · exact ⟨guard35P18,covers35P18⟩
  · exact ⟨guard35P19,covers35P19⟩
  · exact ⟨guard35P20,covers35P20⟩
  · exact ⟨guard35P21,covers35P21⟩
  · exact ⟨guard35P22,covers35P22⟩
  · exact ⟨.empty _ _ _ 23,by decide +kernel⟩
  · exact ⟨.empty _ _ _ 24,by decide +kernel⟩
  · exact ⟨guard35P25,covers35P25⟩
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
theorem global_le_thirty_five (A : Finset G) (safe : Free A) : A.card≤35 := by
  by_contra! large
  obtain ⟨U,sub,sz⟩:=Finset.exists_subset_card_eq (show 36≤A.card by omega)
  have uf : Free U := by
    intro a d nz bad;exact safe a d nz ⟨sub bad.1,sub bad.2.1,sub bad.2.2.1,sub bad.2.2.2⟩
  obtain ⟨V,vc,vf,vh,vq⟩:=reduce_thirty_six U sz uf
  obtain ⟨B,bc,bf,bh,bq,minimal⟩:=normalize V vc vf vh vq
  have hit:=inTab11 B bf bq minimal
  have small:=word_bounded B
  let p:=quarterWord B/2^18
  have limit : p<128 := by dsimp [p];omega
  obtain ⟨guard,hguard⟩:=allCovered ⟨p,limit⟩
  have end_:=covered_exclusion guard hguard B bf rfl hit
  omega
#print axioms global_le_thirty_five
end Erdos142UpperThirtyFive
