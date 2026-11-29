import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 10 and deletion budget 2. -/
namespace Local2Part010
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,4,5,7,10,11,12,13,17,23,24,27,31,33,34,35,36,37,38,39,41,44,48,49,50,52,55,59,60,61,62,63,64,66,68,74,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,95,96,97,98,99,100,18,19,20,22,28,30,43,58,71,72,94]
private def certificate : Tree := (.split (V 353271038053) (.split (V 570511409354) (.split (V 950294697094) (.split (V 598344385219) (.split (V 1873417704884) (.split (V 490976744984) (.split (V 1223283736885) (.split (V 1120183031421) (.split (V 407229848781) (.split (V 190357162259) (.split (V 2121258451752) (.split (V 165119378722) (.split (V 1065725314540) (.split (V 492062203591) (.split (V 1988320183593) (.split (V 275202629419) (.split (V 983834379256) (.split (V 144163425845) (.split (V 251812354874) (.split (V 196524891038) (.split (V 146586093145) (.split (V 969055968361) (.split (V 1092386342480) (.split (V 2040411146617) (.split (V 93959719389) (.split (V 1198602474527) (.split (V 413412381231) (.split (V 463082640618) (.split (V 202147484025) (.split (V 229041984953) (.split (V 306104276310) (.split (V 174840875081) (.split (V 309589071592) (.split (V 363277797354) (.split (V 1065175487836) (.split (V 1987047300202) (.split (V 924070780412) (.split (V 1881588260449) (.split (V 1873237069568) (.split (V 2121485262136) (.split (V 232256396501) (.split (V 1981716402122) (.split (V 1883119444159) (.split (V 1910053998738) (.split (V 548996866441) (.split (V 1929043485066) (.split (V 1937442889723) (.split (V 2366663090072) (.split (V 1858254459229) (.split (V 2064369738026) (.split (V 2257332019999) (.split (V 2284180446932) (.split (V 2092046836313) (.split (V 1045687100709) (.split (V 2173298381255) (.split (V 2474327036261) (.split (V 1959116560907) (.split (V 1237530824865) (.split (V 1249376495478) (.split (.split (V 1979729990705) (.split (V 303149924568) (.split (V 303149924770) (.split (V 379586237587) (.split (V 303149925570) (.split (V 303887438995) (.split (V 1196703765651) (.split (V 72764511379) (.split (V 303149929824) .room))))))))) (.split (.split (V 354187203534) (.split (V 354187198783) (.split (V 379589352655) (.split (.split (V 354187199807) (.split (V 1994815522100) (.split (V 1898128727247) (.split (V 1979746391287) (.split (V 1979773657816) .room))))) (.split (V 379857788111) (.split (V 1572615734580) (.split (V 1898128727247) (.split (V 354187203831) .room)))))))) (.split (.split (V 2147826877024) (.split (V 387158721120) (.split (V 1225417818632) (.split (V 379910963808) (.split (V 1572569694816) (.split (V 1225417823183) (.split (V 1282927837792) .room))))))) (.split (.split (V 383456920260) (.split (V 2147763684142) (.split (V 304000025284) (.split (V 1196816351947) (.split (V 71803355844) (.split (V 2147763688500) .room)))))) (.split (.split (V 1987250847972) (.split (V 303892120966) (.split (V 1196781241762) (.split (V 71788119430) (.split (V 1282974303636) .room))))) (.split (.split (V 1987252503871) (.split (V 1196807016725) (.split (V 1898228401643) (.split (V 1987252504658) .room)))) (.split (.split (V 1196703813894) (.split (V 1898125657507) (.split (V 303892126824) .room))) (.split (.split (V 1572516943486) (.split (V 1196805358326) .room)) (.split (.split (V 126548951210) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 653642175205797041128263 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 653642175205797041128263=representative 10 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 10 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 10 \ A).card≤2) :
    (A \ representative 10).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part010
