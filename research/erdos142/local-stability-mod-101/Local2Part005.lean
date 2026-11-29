import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 5 and deletion budget 2. -/
namespace Local2Part005
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [1,2,3,5,8,9,11,13,14,15,16,17,18,19,20,24,27,29,30,31,35,36,38,40,42,43,44,45,46,47,48,49,52,55,56,57,61,62,65,67,68,69,72,74,75,76,79,80,81,82,83,84,85,87,89,90,91,92,93,94,95,96,98,99,32,77,86,88,97,100]
private def certificate : Tree := (.split (V 1355885707568) (.split (V 2061161644234) (.split (V 922654082946) (.split (V 489359561961) (.split (V 1172073709972) (.split (V 1358306728765) (.split (V 382608327767) (.split (V 1385937290529) (.split (V 1226811327171) (.split (V 356500559586) (.split (V 245896875875) (.split (V 137457256117) (.split (V 140405146206) (.split (V 59336016791) (.split (V 466274370348) (.split (V 32777379126) (.split (V 332595185943) (.split (V 1146494798005) (.split (V 247262316926) (.split (V 1092806067207) (.split (V 1969246358991) (.split (V 1880413898225) (.split (V 141755631190) (.split (V 520788150046) (.split (V 252892842057) (.split (V 64181355529) (.split (V 437044463790) (.split (V 1986803500934) (.split (V 1144360372202) (.split (V 1118323970706) (.split (V 175582152882) (.split (V 223678236752) (.split (V 1093362551362) (.split (V 122212943447) (.split (V 466845865096) (.split (V 203232531493) (.split (V 282144331086) (.split (V 121934615691) (.split (V 1202077521136) (.split (V 386351813179) (.split (V 151144730896) (.split (V 150071150181) (.split (V 177252145880) (.split (V 1854168452761) (.split (V 1416031979997) (.split (V 1308949306876) (.split (V 521152486611) (.split (V 1256400492363) (.split (V 1149295205389) (.split (V 1230011142189) (.split (V 1203522033584) (.split (V 2023541579689) (.split (V 207006881714) (.split (V 2090351682131) (.split (V 1524312334533) (.split (V 2283694952303) (.split (V 1849883396785) (.split (V 1877033295972) (.split (V 928563126773) (.split (V 1657124981722) (.split (V 1904669091207) (.split (V 1045894238762) (.split (V 1993474677063) (.split (V 1063052594437) (.split (.split (V 250303631841) (.split (.split (V 250228251966) (.split (V 1736792677694) (.split (V 2448725024062) .room))) (.split (V 1708070079248) (.split (V 1035998430116) .room)))) (.split (.split (.split (V 1708084975138) (.split (V 2016848420223) (.split (V 1521080671964) .room))) (.split (V 1708084975138) (.split (V 1736870239615) .room))) (.split (.split (V 2278584409433) (.split (V 1035998436724) .room)) (.split (.split (V 1736916474075) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 315321467838797138891985 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 315321467838797138891985=representative 5 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 5 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 5 \ A).card≤2) :
    (A \ representative 5).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part005
