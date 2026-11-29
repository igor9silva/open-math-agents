import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 11 and deletion budget 2. -/
namespace Local2Part011
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,5,6,7,9,11,12,13,17,20,21,22,24,26,27,28,35,37,39,42,43,44,45,46,47,49,51,53,54,55,56,60,63,65,67,68,70,71,72,73,74,75,76,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,19,32,34,41,69]
private def certificate : Tree := (.split (V 407503274085) (.split (V 1224456651257) (.split (V 462521008330) (.split (V 300124193072) (.split (V 1358102741701) (.split (V 1385407042997) (.split (V 491240358292) (.split (V 1250642657793) (.split (V 1197492457316) (.split (V 434875401202) (.split (V 114177902465) (.split (V 220663939780) (.split (V 167527056168) (.split (V 2067509969706) (.split (V 60439381282) (.split (V 34644853952) (.split (V 142298947371) (.split (V 984091412569) (.split (V 1010941415167) (.split (V 170753214339) (.split (V 144448472455) (.split (V 357312644488) (.split (V 1117838280171) (.split (V 1196980405740) (.split (V 148194810691) (.split (V 1935166604587) (.split (V 303187776543) (.split (V 408911617633) (.split (V 625764484890) (.split (V 409491526991) (.split (V 42158268103) (.split (V 42429847368) (.split (V 1036991288063) (.split (V 983898949315) (.split (V 1145498732425) (.split (V 70882673688) (.split (V 1226839656430) (.split (V 571537184382) (.split (V 1173689472639) (.split (V 1967935248098) (.split (V 467114235619) (.split (V 1147634895325) (.split (V 2073952850200) (.split (V 389264805632) (.split (V 2121576161168) (.split (V 1996426272357) (.split (V 925694599058) (.split (V 2259999610800) (.split (V 627724722368) (.split (V 733143586934) (.split (V 654508690190) (.split (V 1983035345777) (.split (V 655025703794) (.split (V 1929903558312) (.split (V 1051049168850) (.split (V 2416772467671) (.split (V 2236113822396) (.split (V 2306771815483) (.split (V 1877484085750) (.split (V 2184310643110) (.split (V 1263106728040) (.split (V 2200503015946) (.split (V 2395574767677) (.split (V 2580002917637) (.split (V 1116525913974) (.split (.split (V 438182709119) (.split (V 434360013081) (.split (V 1573600085087) .room))) (.split (.split (V 433793859816) (.split (V 433807115163) .room)) (.split (.split (V 494193542738) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 755678803227285964309783 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 755678803227285964309783=representative 11 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 11 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 11 \ A).card≤2) :
    (A \ representative 11).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part011
