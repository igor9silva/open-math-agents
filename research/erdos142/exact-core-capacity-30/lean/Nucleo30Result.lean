import Nucleo30Part000
import Nucleo30Part001
import Nucleo30Part002
import Nucleo30Part003
import Nucleo30Part004
import Nucleo30Part005
import Nucleo30Part006
import Nucleo30Part007
import Nucleo30Part008
import Nucleo30Part009
import Nucleo30Part010
import Nucleo30Part011
import Nucleo30Part012
import Nucleo30Part013
import Nucleo30Part014
import Nucleo30Part015
import Nucleo30Part016
import Nucleo30Part017
import Nucleo30Part018
import Nucleo30Part019
import Nucleo30Part020
import Nucleo30Part021
import Nucleo30Part022
import Nucleo30Part023
import Nucleo30Part024
import Nucleo30Part025
import Nucleo30Part026
import Nucleo30Part027
import Nucleo30Part028
import Nucleo30Part029
import Nucleo30Part030
import Nucleo30Part031
import Nucleo30Part032
import Nucleo30Part033
import Nucleo30Part034
import Nucleo30Part035
import Nucleo30Part036
import Nucleo30Part037
import Nucleo30Part038
import Nucleo30Part039
import Nucleo30Part040
import Nucleo30Part041
import Nucleo30Part042
import Nucleo30Part043
import Nucleo30Part044
import Nucleo30Part045
import Nucleo30Part046
import Nucleo30Part047
import Nucleo30Part048
import Nucleo30Part049
import Nucleo30Part050
import Nucleo30Part051
import Nucleo30Part052
import Nucleo30Part053
import Nucleo30Part054
import Nucleo30Part055
import Nucleo30Part056
import Nucleo30Part057
import Nucleo30Part058
import Nucleo30Part059
import Nucleo30Part060
import Nucleo30Part061
import Nucleo30Part062
import Nucleo30Part063
import Nucleo30Part064
import Nucleo30Part065
import Nucleo30Part066
import Nucleo30Part067
import Nucleo30Part068
import Nucleo30Part069
import Nucleo30Part070
import Nucleo30Part071
import Nucleo30Part072
import Nucleo30Part073
import Nucleo30Part074
import Nucleo30Part075
import Nucleo30Part076
import Nucleo30Part077
import Nucleo30Part078
import Nucleo30Part079
import Nucleo30Part080
import Nucleo30Part081
import Nucleo30Part082
import Nucleo30Part083
import Nucleo30Part084
import Nucleo30Part085
import Nucleo30Part086
import Nucleo30Part087
import Nucleo30Part088
import Nucleo30Part089
import Nucleo30Part090
import Nucleo30Part091
import Nucleo30Part092
import Nucleo30Part093
import Nucleo30Part094
import Nucleo30Part095
import Nucleo30Part096
import Nucleo30Part097
import Nucleo30Part098
import Nucleo30Part099
import Nucleo30Part100
import Nucleo30Part101
import Nucleo30Part102
import Nucleo30Part103
import Nucleo30Part104
import Nucleo30Part105
import Nucleo30Part106
import Nucleo30Part107
import Nucleo30Part108
import Nucleo30Part109
import Nucleo30Part110
import Nucleo30Part111
import Nucleo30Part112
import Nucleo30Part113
import Nucleo30Part114
import Nucleo30Part115
import Nucleo30Part116
import Nucleo30Part117
import Nucleo30Part118
import Nucleo30Part119
import Nucleo30Part120
import Nucleo30Part121
import Nucleo30Part122
import Nucleo30Part123
import Nucleo30Part124
import Nucleo30Part125
import Nucleo30Part126
import Nucleo30Part127
import Nucleo30Part128
import Nucleo30Part129
import Nucleo30Part130
import Nucleo30Part131
import Nucleo30Part132
import Nucleo30Part133

namespace Nucleo30Result
open Erdos142Reduction Erdos142GroupCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def t3 : Tree := .split 93 Nucleo30Part001.tree Nucleo30Part002.tree
private theorem p3 : check 30 t3 1351869398601113881421071581698 35184372088832=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part001.checked,Nucleo30Part002.checked⟩
private def t7 : Tree := .split 39 Nucleo30Part005.tree Nucleo30Part006.tree
private theorem p7 : check 30 t7 1352488368620756553966335099394 633825300114258868712985591808=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part005.checked,Nucleo30Part006.checked⟩
private def t6 : Tree := .split 99 Nucleo30Part004.tree t7
private theorem p6 : check 30 t6 1352488368620756553966335099394 144167964633989120=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part004.checked,p7⟩
private def t12 : Tree := .split 32 Nucleo30Part011.tree Nucleo30Part012.tree
private theorem p12 : check 30 t12 1351869398601113863828885537282 618970019786859201595187457=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part011.checked,Nucleo30Part012.checked⟩
private def t11 : Tree := .split 0 Nucleo30Part010.tree t12
private theorem p11 : check 30 t11 1351869398601113863828885537282 618970019786859201595187456=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part010.checked,p12⟩
private def t10 : Tree := .split 40 Nucleo30Part009.tree t11
private theorem p10 : check 30 t10 1351869398601113863828885537282 618970019786858102083559680=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part009.checked,p11⟩
private def t9 : Tree := .split 8 Nucleo30Part008.tree t10
private theorem p9 : check 30 t9 1351869398601113863828885537282 618970019786858102083559424=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part008.checked,p10⟩
private def t8 : Tree := .split 13 Nucleo30Part007.tree t9
private theorem p8 : check 30 t8 1351869398601113863828885537282 618970019786858102083551232=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part007.checked,p9⟩
private def t5 : Tree := .split 89 t6 t8
private theorem p5 : check 30 t5 1351869398601113863828885537282 144167964633989120=true :=
  Bool.and_eq_true_iff.mpr ⟨p6,p8⟩
private def t4 : Tree := .split 57 Nucleo30Part003.tree t5
private theorem p4 : check 30 t4 1351869398601113863828885537282 52776558133248=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part003.checked,p5⟩
private def t2 : Tree := .split 44 t3 t4
private theorem p2 : check 30 t2 1351869398601113863828885537282 35184372088832=true :=
  Bool.and_eq_true_iff.mpr ⟨p3,p4⟩
private def t1 : Tree := .split 45 Nucleo30Part000.tree t2
private theorem p1 : check 30 t1 1351869398601113863828885537282 0=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part000.checked,p2⟩
private def t16 : Tree := .split 41 Nucleo30Part013.tree Nucleo30Part014.tree
private theorem p16 : check 30 t16 1273260206106492216510230102786 79228162514264337593543950336=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part013.checked,Nucleo30Part014.checked⟩
private def t20 : Tree := .split 22 Nucleo30Part018.tree Nucleo30Part019.tree
private theorem p20 : check 30 t20 1273260206106492216510230102530 79228167236630838055375216896=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part018.checked,Nucleo30Part019.checked⟩
private def t19 : Tree := .split 13 Nucleo30Part017.tree t20
private theorem p19 : check 30 t19 1273260206106492216510230102530 79228167236630838055375208704=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part017.checked,p20⟩
private def t18 : Tree := .split 44 Nucleo30Part016.tree t19
private theorem p18 : check 30 t18 1273260206106492216510230102530 79228167236630820463189164288=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part016.checked,p19⟩
private def t17 : Tree := .split 72 Nucleo30Part015.tree t18
private theorem p17 : check 30 t17 1273260206106492216510230102530 79228162514264337593543950592=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part015.checked,p18⟩
private def t15 : Tree := .split 8 t16 t17
private theorem p15 : check 30 t15 1273260206106492216510230102530 79228162514264337593543950336=true :=
  Bool.and_eq_true_iff.mpr ⟨p16,p17⟩
private def t27 : Tree := .split 56 Nucleo30Part025.tree Nucleo30Part026.tree
private theorem p27 : check 30 t27 1907085506220606917121142751746 237766770058696376625487937536=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part025.checked,Nucleo30Part026.checked⟩
private def t26 : Tree := .split 61 Nucleo30Part024.tree t27
private theorem p26 : check 30 t26 1907085506220606917121142751746 237766770056390533616274243584=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part024.checked,p27⟩
private def t25 : Tree := .split 82 Nucleo30Part023.tree t26
private theorem p25 : check 30 t25 1907085506220606917121142751746 237761934353112075099575418880=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part023.checked,p26⟩
private def t24 : Tree := .split 76 Nucleo30Part022.tree t25
private theorem p24 : check 30 t24 1907085506220606917121142751746 237761858795248349185251999744=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part022.checked,p25⟩
private def t23 : Tree := .split 97 Nucleo30Part021.tree t24
private theorem p23 : check 30 t23 1907085506220606917121142751746 79305533766719673998164099072=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part021.checked,p24⟩
private def t22 : Tree := .split 86 Nucleo30Part020.tree t23
private theorem p22 : check 30 t22 1907085506220606917121142751746 79228162514264337730982903808=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part020.checked,p23⟩
private def t30 : Tree := .split 44 Nucleo30Part028.tree Nucleo30Part029.tree
private theorem p30 : check 30 t30 1273269877513049133406188798466 713053462628379038479334637568=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part028.checked,Nucleo30Part029.checked⟩
private def t29 : Tree := .split 17 Nucleo30Part027.tree t30
private theorem p29 : check 30 t29 1273269877513049133406188798466 713053462628379038479334506496=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part027.checked,p30⟩
private def t33 : Tree := .split 32 Nucleo30Part031.tree Nucleo30Part032.tree
private theorem p33 : check 30 t33 1273260206106636331560867004930 713063134034935955512765710336=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part031.checked,Nucleo30Part032.checked⟩
private def t32 : Tree := .split 25 Nucleo30Part030.tree t33
private theorem p32 : check 30 t32 1273260206106636331560867004930 713063134034935955512732155904=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part030.checked,p33⟩
private def t37 : Tree := .split 36 Nucleo30Part035.tree Nucleo30Part036.tree
private theorem p37 : check 30 t37 1273260206106492233964977193474 752677215292212239497584181248=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part035.checked,Nucleo30Part036.checked⟩
private def t36 : Tree := .split 22 Nucleo30Part034.tree t37
private theorem p36 : check 30 t36 1273260206106492233964977193474 752677215292212239497579986944=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part034.checked,p37⟩
private def t35 : Tree := .split 95 Nucleo30Part033.tree t36
private theorem p35 : check 30 t35 1273260206106492233964977193474 713063134035080070700808011776=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part033.checked,p36⟩
private def t40 : Tree := .split 12 Nucleo30Part038.tree Nucleo30Part039.tree
private theorem p40 : check 30 t40 1273260206106492218571814404610 713063134035080088292998250496=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part038.checked,Nucleo30Part039.checked⟩
private def t39 : Tree := .split 22 Nucleo30Part037.tree t40
private theorem p39 : check 30 t39 1273260206106492218571814404610 713063134035080088292994056192=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part037.checked,p40⟩
private def t43 : Tree := .split 95 Nucleo30Part041.tree Nucleo30Part042.tree
private theorem p43 : check 30 t43 1275736086185062976922589397506 713063134035080090492021506048=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part041.checked,Nucleo30Part042.checked⟩
private def t42 : Tree := .split 22 Nucleo30Part040.tree t43
private theorem p42 : check 30 t42 1275736086185062976922589397506 713063134035080090492017311744=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part040.checked,p43⟩
private def t47 : Tree := .split 86 Nucleo30Part046.tree Nucleo30Part047.tree
private theorem p47 : check 30 t47 1273260206106492216372791149058 725442543872666858980299112448=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part046.checked,Nucleo30Part047.checked⟩
private def t46 : Tree := .split 73 Nucleo30Part045.tree t47
private theorem p46 : check 30 t46 1273260206106492216372791149058 725442534427933893241008685056=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part045.checked,p47⟩
private def t45 : Tree := .split 93 Nucleo30Part044.tree t46
private theorem p45 : check 30 t45 1273260206106492216372791149058 715539014113650851041815691264=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part044.checked,p46⟩
private def t44 : Tree := .split 17 Nucleo30Part043.tree t45
private theorem p44 : check 30 t44 1273260206106492216372791149058 715539014113650851041815560192=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part043.checked,p45⟩
private def t41 : Tree := .split 91 t42 t44
private theorem p41 : check 30 t41 1273260206106492216372791149058 713063134035080090492017311744=true :=
  Bool.and_eq_true_iff.mpr ⟨p42,p44⟩
private def t38 : Tree := .split 41 t39 t41
private theorem p38 : check 30 t38 1273260206106492216372791149058 713063134035080088292994056192=true :=
  Bool.and_eq_true_iff.mpr ⟨p39,p41⟩
private def t34 : Tree := .split 44 t35 t38
private theorem p34 : check 30 t34 1273260206106492216372791149058 713063134035080070700808011776=true :=
  Bool.and_eq_true_iff.mpr ⟨p35,p38⟩
private def t31 : Tree := .split 57 t32 t34
private theorem p31 : check 30 t31 1273260206106492216372791149058 713063134034935955512732155904=true :=
  Bool.and_eq_true_iff.mpr ⟨p32,p34⟩
private def t28 : Tree := .split 83 t29 t31
private theorem p28 : check 30 t28 1273260206106492216372791149058 713053462628379038479334506496=true :=
  Bool.and_eq_true_iff.mpr ⟨p29,p31⟩
private def t21 : Tree := .split 99 t22 t28
private theorem p21 : check 30 t21 1273260206106492216372791149058 79228162514264337730982903808=true :=
  Bool.and_eq_true_iff.mpr ⟨p22,p28⟩
private def t14 : Tree := .split 37 t15 t21
private theorem p14 : check 30 t14 1273260206106492216372791149058 79228162514264337593543950336=true :=
  Bool.and_eq_true_iff.mpr ⟨p15,p21⟩
private def t52 : Tree := .split 98 Nucleo30Part050.tree Nucleo30Part051.tree
private theorem p52 : check 30 t52 1272641236086849546026550886914 89750652848190069930190700544=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part050.checked,Nucleo30Part051.checked⟩
private def t51 : Tree := .split 93 Nucleo30Part049.tree t52
private theorem p51 : check 30 t51 1272641236086849546026550886914 79847132533907027730997706752=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part049.checked,p52⟩
private def t50 : Tree := .split 22 Nucleo30Part048.tree t51
private theorem p50 : check 30 t50 1272641236086849546026550886914 79847132533907027730993512448=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part048.checked,p51⟩
private def t55 : Tree := .split 99 Nucleo30Part053.tree Nucleo30Part054.tree
private theorem p55 : check 30 t55 1272641236086921586028402770434 89750652848190087522372550656=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part053.checked,Nucleo30Part054.checked⟩
private def t54 : Tree := .split 93 Nucleo30Part052.tree t55
private theorem p54 : check 30 t54 1272641236086921586028402770434 79847132533907045323179556864=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part052.checked,p55⟩
private def t58 : Tree := .split 65 Nucleo30Part056.tree Nucleo30Part057.tree
private theorem p58 : check 30 t58 1906466536200964229182716445186 79847132534123218105293340672=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part056.checked,Nucleo30Part057.checked⟩
private def t57 : Tree := .split 57 Nucleo30Part055.tree t58
private theorem p57 : check 30 t57 1906466536200964229182716445186 79847132533979102917217484800=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part055.checked,p58⟩
private def t61 : Tree := .split 57 Nucleo30Part059.tree Nucleo30Part060.tree
private theorem p61 : check 30 t61 1272641236091461214452792230402 713672432648093803665573281792=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part059.checked,Nucleo30Part060.checked⟩
private def t66 : Tree := .split 73 Nucleo30Part065.tree Nucleo30Part066.tree
private theorem p66 : check 30 t66 1272641236086849528434364842498 713673037115615297548612403200=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part065.checked,Nucleo30Part066.checked⟩
private def t65 : Tree := .split 17 Nucleo30Part064.tree t66
private theorem p65 : check 30 t65 1272641236086849528434364842498 713673037115615297548612272128=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part064.checked,p66⟩
private def t64 : Tree := .split 79 Nucleo30Part063.tree t65
private theorem p64 : check 30 t64 1272641236086849528434364842498 713672432652705490234024919040=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part063.checked,p65⟩
private def t63 : Tree := .split 39 Nucleo30Part062.tree t64
private theorem p63 : check 30 t63 1272641236086849528434364842498 713672432652705489684269105152=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part062.checked,p64⟩
private def t62 : Tree := .split 28 Nucleo30Part061.tree t63
private theorem p62 : check 30 t62 1272641236086849528434364842498 713672432652705489684000669696=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part061.checked,p63⟩
private def t60 : Tree := .split 62 t61 t62
private theorem p60 : check 30 t60 1272641236086849528434364842498 713672432648093803665573281792=true :=
  Bool.and_eq_true_iff.mpr ⟨p61,p62⟩
private def t59 : Tree := .split 22 Nucleo30Part058.tree t60
private theorem p59 : check 30 t59 1272641236086849528434364842498 713672432648093803665569087488=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part058.checked,p60⟩
private def t56 : Tree := .split 99 t57 t59
private theorem p56 : check 30 t56 1272641236086849528434364842498 79847132533979102917217484800=true :=
  Bool.and_eq_true_iff.mpr ⟨p57,p59⟩
private def t53 : Tree := .split 56 t54 t56
private theorem p53 : check 30 t53 1272641236086849528434364842498 79847132533907045323179556864=true :=
  Bool.and_eq_true_iff.mpr ⟨p54,p56⟩
private def t49 : Tree := .split 44 t50 t53
private theorem p49 : check 30 t49 1272641236086849528434364842498 79847132533907027730993512448=true :=
  Bool.and_eq_true_iff.mpr ⟨p50,p53⟩
private def t71 : Tree := .split 91 Nucleo30Part069.tree Nucleo30Part070.tree
private theorem p71 : check 30 t71 1272641236086849543827531825666 79847141979792917173914042368=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part069.checked,Nucleo30Part070.checked⟩
private def t70 : Tree := .split 73 Nucleo30Part068.tree t71
private theorem p70 : check 30 t70 1272641236086849543827531825666 79847132535059951434623614976=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part068.checked,p71⟩
private def t69 : Tree := .split 60 Nucleo30Part067.tree t70
private theorem p69 : check 30 t69 1272641236086849543827531825666 79847132533907029930016768000=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part067.checked,p70⟩
private def t74 : Tree := .split 32 Nucleo30Part072.tree Nucleo30Part073.tree
private theorem p74 : check 30 t74 1282544756401132586026720625154 79847132533907029930020970496=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part072.checked,Nucleo30Part073.checked⟩
private def t73 : Tree := .split 13 Nucleo30Part071.tree t74
private theorem p73 : check 30 t73 1282544756401132586026720625154 79847132533907029930020962304=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part071.checked,p74⟩
private def t79 : Tree := .split 39 Nucleo30Part078.tree Nucleo30Part079.tree
private theorem p79 : check 30 t79 1272641236086849543827527631362 89750662317134389465248169984=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part078.checked,Nucleo30Part079.checked⟩
private def t78 : Tree := .split 60 Nucleo30Part077.tree t79
private theorem p78 : check 30 t78 1272641236086849543827527631362 89750662315981467960641323008=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part077.checked,p79⟩
private def t77 : Tree := .split 73 Nucleo30Part076.tree t78
private theorem p77 : check 30 t77 1272641236086849543827527631362 89750652871248502221350895616=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part076.checked,p78⟩
private def t76 : Tree := .split 62 Nucleo30Part075.tree t77
private theorem p76 : check 30 t76 1272641236086849543827527631362 89750652866636816202923507712=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part075.checked,p77⟩
private def t75 : Tree := .split 64 Nucleo30Part074.tree t76
private theorem p75 : check 30 t75 1272641236086849543827527631362 89750652848190072129213956096=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part074.checked,p76⟩
private def t72 : Tree := .split 93 t73 t75
private theorem p72 : check 30 t72 1272641236086849543827527631362 79847132533907029930020962304=true :=
  Bool.and_eq_true_iff.mpr ⟨p73,p75⟩
private def t68 : Tree := .split 22 t69 t72
private theorem p68 : check 30 t68 1272641236086849543827527631362 79847132533907029930016768000=true :=
  Bool.and_eq_true_iff.mpr ⟨p69,p72⟩
private def t83 : Tree := .split 91 Nucleo30Part081.tree Nucleo30Part082.tree
private theorem p83 : check 30 t83 1272641236091605327441844830722 79847132681481000111879225344=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part081.checked,Nucleo30Part082.checked⟩
private def t82 : Tree := .split 67 Nucleo30Part080.tree t83
private theorem p82 : check 30 t82 1272641236091605327441844830722 79847132533907047522202812416=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part080.checked,p83⟩
private def t86 : Tree := .split 99 Nucleo30Part084.tree Nucleo30Part085.tree
private theorem p86 : check 30 t86 1272641236086993641423685878274 79847208096382459454953619456=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part084.checked,Nucleo30Part085.checked⟩
private def t85 : Tree := .split 76 Nucleo30Part083.tree t86
private theorem p85 : check 30 t85 1272641236086993641423685878274 79847132538518733540630200320=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part083.checked,p86⟩
private def t88 : Tree := .split 73 Nucleo30Part086.tree Nucleo30Part087.tree
private theorem p88 : check 30 t88 1272641236086993641423417443074 79847132538518733540898635776=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part086.checked,Nucleo30Part087.checked⟩
private def t93 : Tree := .split 39 Nucleo30Part092.tree Nucleo30Part093.tree
private theorem p93 : check 30 t93 1272641236086993641423417442818 79847132538518769824782356737=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part092.checked,Nucleo30Part093.checked⟩
private def t92 : Tree := .split 12 Nucleo30Part091.tree t93
private theorem p92 : check 30 t92 1272641236086993641423417442818 79847132538518769824782352641=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part091.checked,p93⟩
private def t91 : Tree := .split 0 Nucleo30Part090.tree t92
private theorem p91 : check 30 t91 1272641236086993641423417442818 79847132538518769824782352640=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part090.checked,p92⟩
private def t90 : Tree := .split 40 Nucleo30Part089.tree t91
private theorem p90 : check 30 t90 1272641236086993641423417442818 79847132538518768725270724864=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part089.checked,p91⟩
private def t89 : Tree := .split 45 Nucleo30Part088.tree t90
private theorem p89 : check 30 t89 1272641236086993641423417442818 79847132538518733540898636032=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part088.checked,p90⟩
private def t87 : Tree := .split 8 t88 t89
private theorem p87 : check 30 t87 1272641236086993641423417442818 79847132538518733540898635776=true :=
  Bool.and_eq_true_iff.mpr ⟨p88,p89⟩
private def t84 : Tree := .split 28 t85 t87
private theorem p84 : check 30 t84 1272641236086993641423417442818 79847132538518733540630200320=true :=
  Bool.and_eq_true_iff.mpr ⟨p85,p87⟩
private def t81 : Tree := .split 62 t82 t84
private theorem p81 : check 30 t81 1272641236086993641423417442818 79847132533907047522202812416=true :=
  Bool.and_eq_true_iff.mpr ⟨p82,p84⟩
private def t100 : Tree := .split 65 Nucleo30Part099.tree Nucleo30Part100.tree
private theorem p100 : check 30 t100 1272641236086849561419713675778 82352026832292674360269996288=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part099.checked,Nucleo30Part100.checked⟩
private def t99 : Tree := .split 91 Nucleo30Part098.tree t100
private theorem p99 : check 30 t99 1272641236086849561419713675778 79876146753721913810471747840=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part098.checked,p100⟩
private def t98 : Tree := .split 84 Nucleo30Part097.tree t99
private theorem p98 : check 30 t98 1272641236086849561419713675778 79856803940608079743676449024=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part097.checked,p99⟩
private def t97 : Tree := .split 17 Nucleo30Part096.tree t98
private theorem p97 : check 30 t97 1272641236086849561419713675778 79856803940608079743676317952=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part096.checked,p98⟩
private def t96 : Tree := .split 8 Nucleo30Part095.tree t97
private theorem p96 : check 30 t96 1272641236086849561419713675778 79856803940608079743676317696=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part095.checked,p97⟩
private def t95 : Tree := .split 83 Nucleo30Part094.tree t96
private theorem p95 : check 30 t95 1272641236086849561419713675778 79847132534051162710278668288=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part094.checked,p96⟩
private def t105 : Tree := .split 76 Nucleo30Part103.tree Nucleo30Part104.tree
private theorem p105 : check 30 t105 1906466536205575913002120577538 79924503788812377171045646336=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part103.checked,Nucleo30Part104.checked⟩
private def t109 : Tree := .split 83 Nucleo30Part108.tree Nucleo30Part109.tree
private theorem p109 : check 30 t109 1272641236091461212253768974850 1030662453959984428293577252864=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part108.checked,Nucleo30Part109.checked⟩
private def t108 : Tree := .split 13 Nucleo30Part107.tree t109
private theorem p108 : check 30 t108 1272641236091461212253768974850 1030662453959984428293577244672=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part107.checked,p109⟩
private def t107 : Tree := .split 22 Nucleo30Part106.tree t108
private theorem p107 : check 30 t107 1272641236091461212253768974850 1030662453959984428293573050368=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part106.checked,p108⟩
private def t106 : Tree := .split 98 Nucleo30Part105.tree t107
private theorem p106 : check 30 t106 1272641236091461212253768974850 713749803902927077919397249024=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part105.checked,p107⟩
private def t104 : Tree := .split 99 t105 t106
private theorem p104 : check 30 t104 1272641236091461212253768974850 79924503788812377171045646336=true :=
  Bool.and_eq_true_iff.mpr ⟨p105,p106⟩
private def t103 : Tree := .split 86 Nucleo30Part102.tree t104
private theorem p103 : check 30 t103 1272641236091461212253768974850 79847132536357040903864451072=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part102.checked,p104⟩
private def t102 : Tree := .split 61 Nucleo30Part101.tree t103
private theorem p102 : check 30 t102 1272641236091461212253768974850 79847132534051197894650757120=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part101.checked,p103⟩
private def t115 : Tree := .split 22 Nucleo30Part114.tree Nucleo30Part115.tree
private theorem p115 : check 30 t115 1906466536200964226983693189634 397997722637311457571500982272=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part114.checked,Nucleo30Part115.checked⟩
private def t114 : Tree := .split 27 Nucleo30Part113.tree t115
private theorem p114 : check 30 t114 1906466536200964226983693189634 397997722637311457571366764544=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part113.checked,p115⟩
private def t113 : Tree := .split 98 Nucleo30Part112.tree t114
private theorem p113 : check 30 t113 1906466536200964226983693189634 81085072580254107197190963200=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part112.checked,p114⟩
private def t112 : Tree := .split 90 Nucleo30Part111.tree t113
private theorem p112 : check 30 t112 1906466536200964226983693189634 79847132540968726922291838976=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part111.checked,p113⟩
private def t111 : Tree := .split 61 Nucleo30Part110.tree t112
private theorem p111 : check 30 t111 1906466536200964226983693189634 79847132538662883913078145024=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part110.checked,p112⟩
private def t122 : Tree := .split 32 Nucleo30Part121.tree Nucleo30Part122.tree
private theorem p122 : check 30 t122 1272641245531582491974632014338 713672437393590812704296141057=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part121.checked,Nucleo30Part122.checked⟩
private def t121 : Tree := .split 0 Nucleo30Part120.tree t122
private theorem p121 : check 30 t121 1272641245531582491974632014338 713672437393590812704296141056=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part120.checked,p122⟩
private def t120 : Tree := .split 40 Nucleo30Part119.tree t121
private theorem p120 : check 30 t120 1272641245531582491974632014338 713672437393590811604784513280=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part119.checked,p121⟩
private def t119 : Tree := .split 8 Nucleo30Part118.tree t120
private theorem p119 : check 30 t119 1272641245531582491974632014338 713672437393590811604784513024=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part118.checked,p120⟩
private def t118 : Tree := .split 64 Nucleo30Part117.tree t119
private theorem p118 : check 30 t118 1272641245531582491974632014338 713672437375144067531074961408=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part117.checked,p119⟩
private def t117 : Tree := .split 72 Nucleo30Part116.tree t118
private theorem p117 : check 30 t117 1272641245531582491974632014338 713672432652777584661429747712=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part116.checked,p118⟩
private def t126 : Tree := .split 79 Nucleo30Part125.tree Nucleo30Part126.tree
private theorem p126 : check 30 t126 1272641236086849526235341718018 713677277800789008917418999840=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part125.checked,Nucleo30Part126.checked⟩
private def t125 : Tree := .split 5 Nucleo30Part124.tree t126
private theorem p125 : check 30 t125 1272641236086849526235341718018 713677277800789008917418999808=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part124.checked,p126⟩
private def t124 : Tree := .split 82 Nucleo30Part123.tree t125
private theorem p124 : check 30 t124 1272641236086849526235341718018 713672442097510550400720175104=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part123.checked,p125⟩
private def t132 : Tree := .split 88 Nucleo30Part132.tree Nucleo30Part133.tree
private theorem p132 : check 30 t132 1272641236086849526235341586946 723575962414099436158882816001=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part132.checked,Nucleo30Part133.checked⟩
private def t131 : Tree := .split 39 Nucleo30Part131.tree t132
private theorem p131 : check 30 t131 1272641236086849526235341586946 723575962414099435609127002113=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part131.checked,p132⟩
private def t130 : Tree := .split 13 Nucleo30Part130.tree t131
private theorem p130 : check 30 t130 1272641236086849526235341586946 723575962414099435609126993921=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part130.checked,p131⟩
private def t129 : Tree := .split 0 Nucleo30Part129.tree t130
private theorem p129 : check 30 t129 1272641236086849526235341586946 723575962414099435609126993920=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part129.checked,p130⟩
private def t128 : Tree := .split 61 Nucleo30Part128.tree t129
private theorem p128 : check 30 t128 1272641236086849526235341586946 723575962411793592599913299968=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part128.checked,p129⟩
private def t127 : Tree := .split 93 Nucleo30Part127.tree t128
private theorem p127 : check 30 t127 1272641236086849526235341586946 713672442097510550400720306176=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo30Part127.checked,p128⟩
private def t123 : Tree := .split 17 t124 t127
private theorem p123 : check 30 t123 1272641236086849526235341586946 713672442097510550400720175104=true :=
  Bool.and_eq_true_iff.mpr ⟨p124,p127⟩
private def t116 : Tree := .split 73 t117 t123
private theorem p116 : check 30 t116 1272641236086849526235341586946 713672432652777584661429747712=true :=
  Bool.and_eq_true_iff.mpr ⟨p117,p123⟩
private def t110 : Tree := .split 99 t111 t116
private theorem p110 : check 30 t110 1272641236086849526235341586946 79847132538662883913078145024=true :=
  Bool.and_eq_true_iff.mpr ⟨p111,p116⟩
private def t101 : Tree := .split 62 t102 t110
private theorem p101 : check 30 t101 1272641236086849526235341586946 79847132534051197894650757120=true :=
  Bool.and_eq_true_iff.mpr ⟨p102,p110⟩
private def t94 : Tree := .split 45 t95 t101
private theorem p94 : check 30 t94 1272641236086849526235341586946 79847132534051162710278668288=true :=
  Bool.and_eq_true_iff.mpr ⟨p95,p101⟩
private def t80 : Tree := .split 57 t81 t94
private theorem p80 : check 30 t80 1272641236086849526235341586946 79847132533907047522202812416=true :=
  Bool.and_eq_true_iff.mpr ⟨p81,p94⟩
private def t67 : Tree := .split 44 t68 t80
private theorem p67 : check 30 t67 1272641236086849526235341586946 79847132533907029930016768000=true :=
  Bool.and_eq_true_iff.mpr ⟨p68,p80⟩
private def t48 : Tree := .split 41 t49 t67
private theorem p48 : check 30 t48 1272641236086849526235341586946 79847132533907027730993512448=true :=
  Bool.and_eq_true_iff.mpr ⟨p49,p67⟩
private def t13 : Tree := .split 89 t14 t48
private theorem p13 : check 30 t13 1272641236086849526235341586946 79228162514264337593543950336=true :=
  Bool.and_eq_true_iff.mpr ⟨p14,p48⟩
private def t0 : Tree := .split 96 t1 t13
private theorem p0 : check 30 t0 1272641236086849526235341586946 0=true :=
  Bool.and_eq_true_iff.mpr ⟨p1,p13⟩

def core : Finset G := {1, -1, 9, -9, 16, -16, 24, -24, 26, -26, 31, -31}
theorem upper {A : Finset G} (good : Free A) (contains : core ⊆ A) : A.card≤30 := by
  have mem : ∀ z : G, (1272641236086849526235341586946 : ℕ).testBit z.val=true → z∈core := by decide +kernel
  exact sound t0 (fun z hz => contains (mem z hz)) (by simp) good p0

#print axioms upper

private def witness : Finset G := Finset.univ.filter (fun z : G => (2107631878251590110350540218882 : ℕ).testBit z.val=true)
theorem exact_capacity : IsGreatest {n : ℕ | ∃ A : Finset G, core⊆A ∧ Free A ∧ A.card=n} 30 := by
  constructor
  · refine ⟨witness,by decide +kernel,?_,by decide +kernel⟩
    unfold Free
    decide +kernel
  · rintro _ ⟨A,h,g,rfl⟩
    exact upper g h

#print axioms exact_capacity
end Nucleo30Result
