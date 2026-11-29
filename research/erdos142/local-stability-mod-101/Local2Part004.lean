import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 4 and deletion budget 2. -/
namespace Local2Part004
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [1,2,5,8,9,11,13,16,17,18,19,20,24,27,29,30,31,35,38,40,42,43,44,45,46,47,48,52,55,56,57,61,62,65,67,68,69,72,74,75,76,80,81,82,83,84,85,87,88,89,90,91,92,93,94,95,96,98,99,100,3,14,15,36,41,49,77,79,86,97]
private def certificate : Tree := (.split (V 1355885707568) (.split (V 1871280144586) (.split (V 1465390879977) (.split (V 1172073709972) (.split (V 1198915650959) (.split (V 382608327767) (.split (V 1385937290529) (.split (V 245896875875) (.split (V 137457256117) (.split (V 140405146206) (.split (V 59336016791) (.split (V 466274370348) (.split (V 358900210998) (.split (V 141469141271) (.split (V 87516924085) (.split (V 247262316926) (.split (V 1092802904389) (.split (V 1969244687823) (.split (V 141755631190) (.split (V 520788150046) (.split (V 274367678537) (.split (V 414212834401) (.split (V 437044463790) (.split (V 1986803500934) (.split (V 1144360372202) (.split (V 1118323970706) (.split (V 175582152882) (.split (V 1093362551362) (.split (V 1225702891206) (.split (V 466845865096) (.split (V 95038559269) (.split (V 42699904334) (.split (V 121934615691) (.split (V 1202077521136) (.split (V 386351813179) (.split (V 71413059856) (.split (V 150132065893) (.split (V 177252145880) (.split (V 230402379417) (.split (V 1416031979997) (.split (V 1308927860220) (.split (V 1256400492363) (.split (V 1149295205389) (.split (V 2049311345026) (.split (V 1203522033584) (.split (V 1230640925256) (.split (V 207006881714) (.split (V 2090351682131) (.split (V 470882195675) (.split (V 1524312334533) (.split (V 2283694952303) (.split (V 1849883396785) (.split (V 1877033291831) (.split (V 928563126773) (.split (V 1657124981722) (.split (V 1958394058978) (.split (V 1045894237344) (.split (V 1993460078919) (.split (V 2422158003461) (.split (V 2020597255562) (.split (.split (V 922654086683) (.split (V 1572551215584) (.split (V 408331750798) (.split (V 922676004738) (.split (V 922654085682) (.split (V 922654088501) (.split (V 1574161833496) (.split (V 922654089446) .room)))))))) (.split (.split (V 299380409027) (.split (V 385548190403) (.split (V 189798993565) (.split (.split (V 148748115153) (.split (V 1226761618957) (.split (V 1226811461186) (.split (V 189824000241) .room)))) (.split (V 1995355620035) (.split (V 1980860105411) (.split (V 2024078216770) .room))))))) (.split (.split (V 408308602594) (.split (V 299401512240) (.split (V 1572569614020) (.split (V 1520973567714) (.split (V 1574123788002) (.split (V 1305419899389) .room)))))) (.split (.split (V 385498241885) (.split (V 385498236203) (.split (V 1995304279109) (.split (V 1980904968475) (.split (V 2009531352561) .room))))) (.split (.split (V 571245921089) (.split (V 1995373578033) (.split (V 1574120785813) (.split (.split (V 1736900494244) .room) .room)))) (.split (.split (V 148748115153) (.split (V 1980820096525) (.split (V 1171487198885) .room))) (.split (.split (V 1980907017762) (.split (V 2016877368866) .room)) (.split (.split (V 2016851662183) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 315321467836602410603729 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 315321467836602410603729=representative 4 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 4 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 4 \ A).card≤2) :
    (A \ representative 4).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part004
