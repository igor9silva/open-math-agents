import FiltroQuatorze101
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
def rows : ℕ → List ℕ
  | 0 => [175103,231423]
  | 1 => [430015,491315]
  | 2 => [699375,771951,780135,780751]
  | 3 => [914663,954287,1042023]
  | 4 => [1223615,1223647,1223677,1256383,1280991,1287103,1289119,1289167,1295327,1297359,1297371,1305039,1305543]
  | 5 => [1404851,1406899,1408819,1408945,1421207,1423283,1437575,1438643,1439651,1506099,1538867,1539635,1569587,1571603]
  | 6 => [1660383,1676767,1692127,1693135,1697261,1698255,1763791,1767897,1796559,1812943,1817757,1821135,1827279,1829071,1829199,1829263,1829319,1829323,1829325,1829327,1833369,1834125]
  | 7 => [1944983,1963207,2020559,2063907]
  | 8 => [2273213,2304959,2305975,2305981,2310073,2312063,2318139,2326323,2336701,2338717,2342809]
  | 9 => [2381819,2390003,2447347,2451383,2455475,2455523,2508671,2512255,2512763,2512859,2516855,2520947,2521467,2574199,2582327,2582375,2586419,2587955]
  | 10 => [2797469,2797485,2801561,2838319,2841903,2842411,2844519,2845543,2846503,2850201,2850595,2858397,2862493,2862877,2866333,2866585,2866969,2874765,2877285,2878861,2881945,2882701]
  | 11 => [3055005,3090279,3106407,3120533,3139173]
  | 12 => [3267545,3292153,3320701,3320765,3320825,3321533,3324889,3333081,3340761,3351487,3353023,3353279,3353407,3353503,3353519,3353527,3353531,3353533,3353535,3355579,3357499,3357625,3361755,3365691,3373371,3373875,3384253,3386269,3390361,3394521,3398553,3406233]
  | 13 => [3438073,3438515,3438547,3439097,3440057,3503027,3560411,3561179,3569979,3570011,3570041,3633971,3635507]
  | 14 => [3730861,3762607,3799449,3849373,3864985,3877295,3877679,3881771,3885871,3889455,3889963,3893551,3893647,3894055,3894117,3897643,3897753,3905949,3910045,3914137,3922329,3926425,3930521]
  | 15 => [3972509,3976605,3980445,3980697,4102557,4103325,4168085]
  | 18 => [4840283,4901743,4902703]
  | 19 => [5032687,5033647,5163631,5163727]
  | 20 => [5430107,5454651,5462843,5471027,5491547]
  | 21 => [5586739,5594931,5599027,5601075,5602099,5602611,5603123,5659451,5659483,5667163,5667635,5667667,5688123,5690575,5691083,5691995,5692211,5716787,5724979,5729075,5731123,5733171,5755699]
  | 22 => [5983085]
  | 25 => [6710903,6711095,6711127,6711143,6711157,6711159,6776629]
  | _ => []
private theorem covers0 : includes rows 0 := by decide +kernel
private theorem covers1 : includes rows 1 := by decide +kernel
private theorem covers2 : includes rows 2 := by decide +kernel
private theorem covers3 : includes rows 3 := by decide +kernel
private theorem covers4 : includes rows 4 := by decide +kernel
private theorem covers5 : includes rows 5 := by decide +kernel
private theorem covers6 : includes rows 6 := by decide +kernel
private theorem covers7 : includes rows 7 := by decide +kernel
private theorem covers8 : includes rows 8 := by decide +kernel
private theorem covers9 : includes rows 9 := by decide +kernel
private theorem covers10 : includes rows 10 := by decide +kernel
private theorem covers11 : includes rows 11 := by decide +kernel
private theorem covers12 : includes rows 12 := by decide +kernel
private theorem covers13 : includes rows 13 := by decide +kernel
private theorem covers14 : includes rows 14 := by decide +kernel
private theorem covers15 : includes rows 15 := by decide +kernel
private theorem covers18 : includes rows 18 := by decide +kernel
private theorem covers19 : includes rows 19 := by decide +kernel
private theorem covers20 : includes rows 20 := by decide +kernel
private theorem covers21 : includes rows 21 := by decide +kernel
private theorem covers22 : includes rows 22 := by decide +kernel
private theorem covers25 : includes rows 25 := by decide +kernel
theorem catalogue (p : Fin 128) : includes rows p.val := by
  obtain ⟨p,hp⟩:=p
  change includes rows p
  interval_cases p
  · exact covers0
  · exact covers1
  · exact covers2
  · exact covers3
  · exact covers4
  · exact covers5
  · exact covers6
  · exact covers7
  · exact covers8
  · exact covers9
  · exact covers10
  · exact covers11
  · exact covers12
  · exact covers13
  · exact covers14
  · exact covers15
  · decide +kernel
  · decide +kernel
  · exact covers18
  · exact covers19
  · exact covers20
  · exact covers21
  · exact covers22
  · decide +kernel
  · decide +kernel
  · exact covers25
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms catalogue
end Erdos142PackedCatalog
