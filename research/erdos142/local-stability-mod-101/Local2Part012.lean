import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 12 and deletion budget 2. -/
namespace Local2Part012
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,4,5,8,9,10,11,15,17,18,19,21,22,23,25,27,28,32,34,35,37,38,42,44,45,46,47,49,50,51,52,54,55,56,58,60,63,65,66,70,71,72,73,74,77,80,81,82,83,84,85,86,88,89,90,91,92,93,94,95,96,97,98,99,100,7,12,26,39,87]
private def certificate : Tree := (.split (V 1980042854501) (.split (V 1492293992650) (.split (V 1995628693380) (.split (V 1092273832744) (.split (V 1908663945399) (.split (V 517818647538) (.split (V 1440002065295) (.split (V 245681358215) (.split (V 1387070560071) (.split (V 1201258889432) (.split (V 1228100716215) (.split (V 1574136989669) (.split (V 247510829130) (.split (V 1494933817019) (.split (V 1064108348471) (.split (V 87790077218) (.split (V 34635062782) (.split (V 957511403088) (.split (V 1852798322060) (.split (V 62045215444) (.split (V 1148700459441) (.split (V 144478359294) (.split (V 169132871226) (.split (V 410510837128) (.split (V 334228839332) (.split (V 437586232812) (.split (V 173701449410) (.split (V 2014101232750) (.split (V 276516920728) (.split (V 228455629940) (.split (V 439198569504) (.split (V 204342940906) (.split (V 68463304291) (.split (V 360542183111) (.split (V 147131160090) (.split (V 331875682276) (.split (V 280043115464) (.split (V 1228380984364) (.split (V 70889132611) (.split (V 97772279421) (.split (V 1282702591395) (.split (V 1906768677240) (.split (V 179166567429) (.split (V 152829351651) (.split (V 47317999201) (.split (V 1521821931437) (.split (V 1101253369865) (.split (V 2068870340498) (.split (V 1284054698077) (.split (V 1311130112047) (.split (V 2255709495689) (.split (V 1963680499612) (.split (V 655030526648) (.split (V 287103361621) (.split (V 2416525583234) (.split (V 1682700749783) (.split (V 2446618644337) (.split (V 1877313440827) (.split (V 1008556906721) (.split (V 2226723443340) (.split (V 1966427575024) (.split (V 1851536919321) (.split (V 992731076739) (.split (V 579053836812) (.split (V 1879204076143) (.split (.split (V 325403461914) (.split (V 977948545095) (.split (V 1057426950426) .room))) (.split (.split (V 1336364385468) (.split (V 1518559235739) .room)) (.split (.split (V 272793732385) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 1021090272117862775742535 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 1021090272117862775742535=representative 12 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 12 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 12 \ A).card≤2) :
    (A \ representative 12).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part012
