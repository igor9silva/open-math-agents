import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 0 and deletion budget 2. -/
namespace Local2Part000
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,4,5,6,9,11,12,16,20,21,22,23,26,28,30,31,33,34,35,36,37,39,40,41,43,47,48,50,57,58,59,60,61,62,63,64,65,66,68,70,73,74,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,95,96,97,98,99,100,19,52,55,94]
private def certificate : Tree := (.split (V 190597496933) (.split (V 1926047629616) (.split (V 1329865736697) (.split (V 1091806527894) (.split (V 29004284813) (.split (V 83544675864) (.split (V 56379759620) (.split (V 30875157288) (.split (V 1414394856032) (.split (V 85369307843) (.split (V 140130091716) (.split (V 137743812883) (.split (V 169653257002) (.split (V 1173348058502) (.split (V 1065440478699) (.split (V 60964848333) (.split (V 1039128790609) (.split (V 519170950837) (.split (V 275164761451) (.split (V 957524463156) (.split (V 519976142013) (.split (V 194635815739) (.split (V 435957499170) (.split (V 329963559840) (.split (V 38409460840) (.split (V 1249868695021) (.split (V 517850089848) (.split (V 171296704989) (.split (V 120552788329) (.split (V 1967724598910) (.split (V 1331199694463) (.split (V 305503016676) (.split (V 437309658446) (.split (V 255832855894) (.split (V 201121453499) (.split (V 359248024920) (.split (V 1281005573556) (.split (V 465016493302) (.split (V 1172610746544) (.split (V 45720323980) (.split (V 598382369997) (.split (V 2020865268942) (.split (V 1389190057726) (.split (V 1899841871457) (.split (V 2067886151007) (.split (V 1935240858179) (.split (V 1521818683776) (.split (V 1981383445159) (.split (V 1203187453601) (.split (V 1883149814441) (.split (V 952795140242) (.split (V 1955689685385) (.split (V 1883949572590) (.split (V 2309466345720) (.split (V 1007047237528) (.split (V 980728893789) (.split (V 1577159385286) (.split (V 1007840907417) (.split (V 682492235831) (.split (V 2045340700629) (.split (V 2119453725027) (.split (V 2579199185549) (.split (V 2146835780337) (.split (V 1222295868245) (.split (V 657980281389) (.split (V 1249350035318) (.split (.split (V 1145959465567) (.split (V 67385803359) .room)) (.split (.split (V 1382713540957) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 45600453371974824420743 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 45600453371974824420743=representative 0 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 0 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 0 \ A).card≤2) :
    (A \ representative 0).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part000
