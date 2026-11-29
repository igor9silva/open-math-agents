import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 3 and deletion budget 2. -/
namespace Local2Part003
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [1,2,3,5,8,9,11,13,14,15,16,17,18,19,20,24,27,29,30,31,35,38,40,42,43,44,45,46,47,48,49,52,55,56,57,61,62,65,67,68,69,72,74,75,76,77,80,81,82,83,84,85,87,88,89,90,91,92,93,94,95,96,98,99,36,50,79,86,97,100]
private def certificate : Tree := (.split (V 1437221650736) (.split (V 1871280144586) (.split (V 922654082946) (.split (V 489359561961) (.split (V 1172073709972) (.split (V 1358306728765) (.split (V 382608327767) (.split (V 1385937290529) (.split (V 1226811327171) (.split (V 356500559586) (.split (V 245896875875) (.split (V 137457256117) (.split (V 140405146206) (.split (V 59336016791) (.split (V 466274370348) (.split (V 32777379126) (.split (V 332600164575) (.split (V 87516924085) (.split (V 114368596350) (.split (V 35438806023) (.split (V 63621385679) (.split (V 141755631190) (.split (V 520788150046) (.split (V 274367678537) (.split (V 414212834401) (.split (V 437044463790) (.split (V 1986803500934) (.split (V 1144360372202) (.split (V 1118323970706) (.split (V 175582152882) (.split (V 223678236752) (.split (V 1093362551362) (.split (V 1225702891206) (.split (V 466845865096) (.split (V 95053042725) (.split (V 42698462542) (.split (V 123008357515) (.split (V 1202077521136) (.split (V 386351813179) (.split (V 71413059856) (.split (V 150132065893) (.split (V 177252145880) (.split (V 1854168452761) (.split (V 335899183189) (.split (V 1308949306876) (.split (V 1995310913058) (.split (V 1256400492363) (.split (V 1149295205389) (.split (V 1230011142189) (.split (V 1203522033584) (.split (V 1230640925256) (.split (V 207006881714) (.split (V 2090351682131) (.split (V 470882195675) (.split (V 1524312334533) (.split (V 2283694952303) (.split (V 1849883396785) (.split (V 2177931415607) (.split (V 928563126773) (.split (V 964858170330) (.split (V 1958394058978) (.split (V 1045894237344) (.split (V 956508510535) (.split (V 1063052594437) (.split (.split (V 1880415290780) (.split (V 1980900004123) (.split (V 2009622595057) (.split (V 1009432086001) .room)))) (.split (.split (V 1988316699759) (.split (.split (V 2024018763108) (.split (V 2016770855917) .room)) (.split (V 1035998430116) .room))) (.split (.split (V 521129301351) (.split (V 1035924233427) .room)) (.split (.split (V 1035998436724) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 315321466712901527016657 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 315321466712901527016657=representative 3 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 3 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 3 \ A).card≤2) :
    (A \ representative 3).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part003
