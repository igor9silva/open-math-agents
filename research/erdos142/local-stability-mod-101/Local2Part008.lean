import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 8 and deletion budget 2. -/
namespace Local2Part008
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,4,5,7,10,11,12,13,17,18,20,22,23,24,27,31,33,34,35,36,37,38,39,41,44,48,49,50,52,55,59,60,61,62,63,64,66,68,71,72,74,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,96,97,98,99,100,15,28,43,45,75,95]
private def certificate : Tree := (.split (V 597290451045) (.split (V 136719712458) (.split (V 1011819320553) (.split (V 598344385219) (.split (V 436482708916) (.split (V 490976744984) (.split (V 1252862936466) (.split (V 1120273864317) (.split (V 1068129534761) (.split (V 1387561370818) (.split (V 1361042555488) (.split (V 2147757310766) (.split (V 462525909267) (.split (V 138013901608) (.split (V 1091790326339) (.split (V 1065690891756) (.split (V 114096971463) (.split (V 1988321838377) (.split (V 519478894379) (.split (V 302006535863) (.split (V 439463857717) (.split (V 325994841983) (.split (V 196511456158) (.split (V 333155026015) (.split (V 201598993800) (.split (V 1908642760272) (.split (V 544773163385) (.split (V 119792128955) (.split (V 173482464287) (.split (V 413412381231) (.split (V 463082640618) (.split (V 255355410348) (.split (V 147974476938) (.split (V 229262562546) (.split (V 176451487817) (.split (V 98590594792) (.split (V 363213522922) (.split (V 310603420520) (.split (V 1916901971582) (.split (V 1282940979282) (.split (V 1986986153209) (.split (V 1255260593660) (.split (V 283860426337) (.split (V 1873237073506) (.split (V 652957585352) (.split (V 232261901525) (.split (V 1981716402122) (.split (V 1005603938495) (.split (V 706657849490) (.split (V 2102701285769) (.split (V 1086136230282) (.split (V 1848849124209) (.split (V 628808360432) (.split (V 1858142200433) (.split (V 2064369738026) (.split (V 954657579807) (.split (V 2288743845745) (.split (V 1008397738585) (.split (V 1018590270091) (.split (V 2046170862023) (.split (V 2474327036261) (.split (V 1959116560907) (.split (V 1237628865111) (.split (V 1169651165046) (.split (.split (V 61226686178) (.split (V 303940339079) (.split (V 1196706874859) (.split (.split (V 1979807474981) .room) .room)))) (.split (.split (V 61226452487) (.split (V 61226687721) (.split (V 1979715224966) .room))) (.split (.split (V 1196707267692) (.split (V 1979733492844) .room)) (.split (.split (V 1987300721959) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 615863531538032733274951 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 615863531538032733274951=representative 8 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 8 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 8 \ A).card≤2) :
    (A \ representative 8).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part008
