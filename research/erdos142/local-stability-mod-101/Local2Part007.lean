import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 7 and deletion budget 2. -/
namespace Local2Part007
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,4,5,7,10,11,12,13,17,18,20,22,23,24,27,31,33,34,35,36,37,38,39,41,43,44,48,49,50,52,55,59,60,61,62,63,64,66,68,72,74,76,77,78,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,28,45,58,71,75,81]
private def certificate : Tree := (.split (V 353271038053) (.split (V 136719712458) (.split (V 1384134381214) (.split (V 598344385219) (.split (V 1873417704884) (.split (V 490976744984) (.split (V 1223283736885) (.split (V 1120183031421) (.split (V 30894932777) (.split (V 303149925570) (.split (V 1225416376928) (.split (V 85644247748) (.split (V 462525909267) (.split (V 138013901608) (.split (V 165119378722) (.split (V 1065690891756) (.split (V 194914180807) (.split (V 1861721244969) (.split (V 519478894379) (.split (V 302006535863) (.split (V 144176664117) (.split (V 325994841983) (.split (V 196511456158) (.split (V 333155026015) (.split (V 360527365511) (.split (V 64984587369) (.split (V 1908642760272) (.split (V 544773163385) (.split (V 119792128955) (.split (V 146907354143) (.split (V 413412381231) (.split (V 463082640618) (.split (V 255355410348) (.split (V 147974477241) (.split (V 306104276310) (.split (V 176451487817) (.split (V 1225222412008) (.split (V 333481461738) (.split (V 310603420520) (.split (V 1282940979282) (.split (V 1147414418681) (.split (V 1255260593660) (.split (V 283860426337) (.split (V 1547593326178) (.split (V 652957585352) (.split (V 1981716402122) (.split (V 1005603938495) (.split (V 1892068823186) (.split (V 1910233063817) (.split (V 1929043485066) (.split (V 1848859189243) (.split (V 628772069272) (.split (V 1858142200433) (.split (V 2064369738026) (.split (V 954657579807) (.split (V 2288743845745) (.split (V 2525838533209) (.split (V 1018590270091) (.split (V 1035486553381) (.split (V 2552866116039) (.split (V 2474327036261) (.split (V 1959116560907) (.split (V 2316909793441) (.split (V 1169651165046) (.split (.split (V 61226687721) (.split (V 1572498638228) (.split (V 1898110846342) (.split (V 1979715224966) .room)))) (.split (.split (V 406701543786) (.split (V 1898128721387) (.split (.split (V 406700314173) .room) .room))) (.split (.split (V 71768249982) (.split (.split (V 2049033067783) .room) .room)) (.split (.split (V 1898111549911) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 615863243307656581595975 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 615863243307656581595975=representative 7 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 7 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 7 \ A).card≤2) :
    (A \ representative 7).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part007
