import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 13 and deletion budget 2. -/
namespace Local2Part013
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [1,3,4,5,7,8,9,12,14,16,17,18,20,21,24,25,27,30,31,32,33,36,37,39,40,41,43,46,50,51,53,54,56,57,58,59,61,62,65,66,67,68,71,73,75,76,78,79,81,82,83,84,85,87,88,89,90,91,92,93,94,95,96,97,98,99,100,23,49,86]
private def certificate : Tree := (.split (V 1871051408270) (.split (V 958114354308) (.split (V 2068331659466) (.split (V 1144728011257) (.split (V 517013427435) (.split (V 1872960357067) (.split (V 56699491763) (.split (V 1855720980591) (.split (V 1332251821446) (.split (V 1439892921450) (.split (V 248574729225) (.split (V 465752359722) (.split (V 381193280818) (.split (V 466562680905) (.split (V 489644509560) (.split (V 86453012357) (.split (V 219883489759) (.split (V 114381850091) (.split (V 1038588872287) (.split (V 88332174631) (.split (V 1915141981271) (.split (V 931216294610) (.split (V 302316277401) (.split (V 91813676321) (.split (V 64434802632) (.split (V 170524673315) (.split (V 38505891535) (.split (V 65526858950) (.split (V 147676006778) (.split (V 92678561203) (.split (V 519276732001) (.split (V 1172821084740) (.split (V 251816088012) (.split (V 1200035596159) (.split (V 278662649370) (.split (V 1438639972240) (.split (V 437364282809) (.split (V 495023294438) (.split (V 280545023421) (.split (V 97465862318) (.split (V 994048103764) (.split (V 1494736493268) (.split (V 985501455511) (.split (V 361703822689) (.split (V 546304318671) (.split (V 1468167933694) (.split (V 924551383618) (.split (V 2094716213164) (.split (V 1256659115421) (.split (V 1310619574362) (.split (V 2202067375754) (.split (V 1883439320937) (.split (V 312285006311) (.split (V 1177754326866) (.split (V 497184051251) (.split (V 2024837404598) (.split (V 2171788497345) (.split (V 2314778824560) (.split (V 1577726124032) (.split (V 2118896929655) (.split (V 2262952579228) (.split (V 2315918759966) (.split (V 2092767748500) (.split (V 2126050545823) (.split (V 1966967983892) (.split (V 993015752271) (.split (V 2201273586123) (.split (.split (V 411846558919) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 1385453130961608346479685 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 1385453130961608346479685=representative 13 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 13 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 13 \ A).card≤2) :
    (A \ representative 13).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part013
