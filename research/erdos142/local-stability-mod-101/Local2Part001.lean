import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 1 and deletion budget 2. -/
namespace Local2Part001
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,4,5,6,9,11,12,16,20,21,22,23,26,28,30,31,33,34,35,36,37,39,40,41,43,47,48,50,52,57,58,59,60,61,63,64,65,66,68,70,73,74,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,19,53,62]
private def certificate : Tree := (.split (V 190597496933) (.split (V 1926047629616) (.split (V 1329865736697) (.split (V 1091806527894) (.split (V 29004284813) (.split (V 83544675864) (.split (V 56379759620) (.split (V 30875157288) (.split (V 1414394856032) (.split (V 85369307843) (.split (V 140130091716) (.split (V 137743812883) (.split (V 169653257002) (.split (V 1173348058502) (.split (V 1065440478699) (.split (V 60964848333) (.split (V 1039128790609) (.split (V 117591508661) (.split (V 275164761451) (.split (V 957524463156) (.split (V 519976142013) (.split (V 194635815739) (.split (V 435957499170) (.split (V 383113780128) (.split (V 38409460840) (.split (V 1249868695021) (.split (V 1276448688504) (.split (V 571578632669) (.split (V 93707310111) (.split (V 41632764265) (.split (V 1967724598910) (.split (V 1331199694463) (.split (V 305503016171) (.split (V 437309658446) (.split (V 201121453499) (.split (V 359248024920) (.split (V 1281005573556) (.split (V 465016493302) (.split (V 1118923655344) (.split (V 45720323980) (.split (V 598382369997) (.split (V 2020865268942) (.split (V 1389190057726) (.split (V 1872990133657) (.split (V 2094423072454) (.split (V 1935280674144) (.split (V 1521818683776) (.split (V 2154255878823) (.split (V 1203187453601) (.split (V 1883195689641) (.split (V 952795140242) (.split (V 1928828117185) (.split (V 1883949572590) (.split (V 1902542770424) (.split (V 1007047237528) (.split (V 471238398301) (.split (V 1577159385286) (.split (V 1007840907417) (.split (V 682492235831) (.split (V 2045340704669) (.split (V 1072257279268) (.split (V 2552687022435) (.split (V 1958662509197) (.split (V 2579466015473) (.split (V 736696128341) (.split (V 2290599905977) (.split (V 1249350035318) (.split (.split (V 67385803359) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 45600480393572588643719 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 45600480393572588643719=representative 1 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 1 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 1 \ A).card≤2) :
    (A \ representative 1).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part001
