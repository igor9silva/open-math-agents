import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 15 and deletion budget 2. -/
namespace Local2Part015
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [2,3,4,5,6,7,11,13,14,15,16,17,19,20,24,26,27,31,34,38,39,41,42,43,44,45,46,48,49,50,51,52,54,55,56,58,59,61,65,66,67,68,69,71,73,74,77,79,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,25,28]
private def certificate : Tree := (.split (V 1853131244532) (.split (V 1871621407632) (.split (V 1600768393620) (.split (V 1411223193173) (.split (V 2015173198430) (.split (V 300112612916) (.split (V 328298349655) (.split (V 1385940670077) (.split (V 1067379032274) (.split (V 573383246532) (.split (V 1120998202278) (.split (V 411253331387) (.split (V 466096754632) (.split (V 547610313714) (.split (V 32787203260) (.split (V 196768530854) (.split (V 88592335757) (.split (V 62547593399) (.split (V 62298670168) (.split (V 1879590503923) (.split (V 63097428894) (.split (V 1068383424478) (.split (V 924072347721) (.split (V 300974196810) (.split (V 253410214618) (.split (V 224793167045) (.split (V 441868224193) (.split (V 411533221171) (.split (V 385320885655) (.split (V 362421126542) (.split (V 303086951536) (.split (V 336114484918) (.split (V 599275374362) (.split (V 1252072349382) (.split (V 520035764608) (.split (V 69823373100) (.split (V 331549578279) (.split (V 388492645416) (.split (V 1175807350405) (.split (V 96696832370) (.split (V 957600487047) (.split (V 124667123225) (.split (V 1255819314789) (.split (V 1361592638367) (.split (V 1388439342645) (.split (V 1227852287641) (.split (V 1282413829729) (.split (V 1175562100523) (.split (V 1390628407681) (.split (V 969868288010) (.split (V 1310888024082) (.split (V 601335340348) (.split (V 1032717555830) (.split (V 312586837710) (.split (V 1497374548463) (.split (V 2070500893368) (.split (V 1629448037049) (.split (V 1178476481494) (.split (V 2443344369690) (.split (V 1930740337428) (.split (V 1930975731913) (.split (V 2306985628299) (.split (V 1153026627712) (.split (V 2046159621280) (.split (V 2066247291237) (.split (V 2395665829652) (.split (V 956768852296) (.split (V 2100343458784) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 1630430616198857967802115 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 1630430616198857967802115=representative 15 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 15 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 15 \ A).card≤2) :
    (A \ representative 15).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part015
