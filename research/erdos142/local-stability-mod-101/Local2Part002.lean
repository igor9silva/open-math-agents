import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 2 and deletion budget 2. -/
namespace Local2Part002
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [2,3,4,5,7,10,11,12,14,15,16,17,23,24,27,28,30,32,33,34,36,37,38,39,41,44,48,49,50,52,55,59,60,61,63,64,66,68,70,71,72,74,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,96,97,98,99,100,20,31,51,79,95]
private def certificate : Tree := (.split (V 1925520657771) (.split (V 597277212975) (.split (V 570455200901) (.split (V 543588439273) (.split (V 300112593503) (.split (V 1412583655002) (.split (V 491082733080) (.split (V 1223283737182) (.split (V 1196692116722) (.split (V 275157948130) (.split (V 1332813742399) (.split (V 246168575181) (.split (V 462550714643) (.split (V 1226500195928) (.split (V 222027694989) (.split (V 195426289144) (.split (V 360517502146) (.split (V 88333813031) (.split (V 194917450949) (.split (V 331262887209) (.split (V 304954623770) (.split (V 222564730045) (.split (V 251819034495) (.split (V 493669500193) (.split (V 170523067993) (.split (V 65034405666) (.split (V 1092285537587) (.split (V 2040411146617) (.split (V 119731063261) (.split (V 1198602471094) (.split (V 277906969935) (.split (V 175316620522) (.split (V 68747760980) (.split (V 1090143081610) (.split (V 177989961801) (.split (V 1493667678282) (.split (V 123016611818) (.split (V 1065175487437) (.split (V 229328574077) (.split (V 985450208159) (.split (V 1959925453876) (.split (V 256651205838) (.split (V 1362608524658) (.split (V 283850595937) (.split (V 2094427885114) (.split (V 934277943240) (.split (V 1068710059221) (.split (V 1981651902454) (.split (V 1005660184767) (.split (V 1032467402898) (.split (V 1032717558153) (.split (V 1123744321486) (.split (V 2144128125809) (.split (V 953883697848) (.split (V 1208609835695) (.split (V 980964237610) (.split (V 954596512194) (.split (V 954977460524) (.split (V 2288989195948) (.split (V 2072113222283) (.split (V 1913206611272) (.split (V 1940047892837) (.split (V 2316717560265) (.split (V 1009897558474) (.split (V 2475051160209) (.split (.split (V 247499441248) (.split (V 306091212919) (.split (V 2141921296503) .room))) (.split (.split (V 303073773751) (.split (V 2141856647351) .room)) (.split (.split (V 2147778872425) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 48003571451185970553667 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 48003571451185970553667=representative 2 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 2 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 2 \ A).card≤2) :
    (A \ representative 2).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part002
