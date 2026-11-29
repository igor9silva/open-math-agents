import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 14 and deletion budget 2. -/
namespace Local2Part014
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [2,3,4,5,7,11,13,14,15,16,17,19,20,24,26,27,31,34,38,39,41,42,43,44,45,46,48,49,50,51,52,54,55,56,58,59,65,66,67,68,69,71,73,74,77,79,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,6,33,40,61]
private def certificate : Tree := (.split (V 2121571206132) (.split (V 1464893703056) (.split (V 1600768393620) (.split (V 1546811229781) (.split (V 625456385588) (.split (V 328308326509) (.split (V 137727268477) (.split (V 302001701074) (.split (V 573383246532) (.split (V 165367978918) (.split (V 167326434089) (.split (V 59417035662) (.split (V 32494126066) (.split (V 32787203260) (.split (V 1362583716262) (.split (V 141469139853) (.split (V 34901936311) (.split (V 61761799256) (.split (V 89183863802) (.split (V 194630802334) (.split (V 168912455257) (.split (V 924072347721) (.split (V 300974196810) (.split (V 253415032412) (.split (V 414746368734) (.split (V 384427902756) (.split (V 442403298611) (.split (V 385320885655) (.split (V 544947276253) (.split (V 2067244768368) (.split (V 148209665718) (.split (V 599275374362) (.split (V 1252072349382) (.split (V 520035764608) (.split (V 1967636160300) (.split (V 331650520103) (.split (V 983894136453) (.split (V 96696829832) (.split (V 957600487047) (.split (V 1281850873369) (.split (V 1255819314789) (.split (V 258318013691) (.split (V 1388439342645) (.split (V 73089388185) (.split (V 1416631557729) (.split (V 1390316887851) (.split (V 1443241762005) (.split (V 179975230819) (.split (V 1443763574802) (.split (V 127815195964) (.split (V 1032717555830) (.split (V 233665594508) (.split (V 1497374548463) (.split (V 953794369755) (.split (V 1629448037049) (.split (V 1178476481494) (.split (V 2443344369690) (.split (V 1930740337428) (.split (V 1551676432585) (.split (V 1939318541372) (.split (V 1152988616440) (.split (V 2368731188384) (.split (V 929718097854) (.split (V 2395576389396) (.split (V 631693515080) (.split (V 2448728266983) (.split (.split (V 1969252441427) (.split (V 1969252435643) .room)) (.split (.split (.split (V 1090188084647) .room) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 1630430616197750168229635 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 1630430616197750168229635=representative 14 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 14 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 14 \ A).card≤2) :
    (A \ representative 14).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part014
