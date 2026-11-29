import Nucleo28Part000
import Nucleo28Part001
import Nucleo28Part002
import Nucleo28Part003
import Nucleo28Part004
import Nucleo28Part005
import Nucleo28Part006
import Nucleo28Part007
import Nucleo28Part008
import Nucleo28Part009
import Nucleo28Part010
import Nucleo28Part011
import Nucleo28Part012
import Nucleo28Part013
import Nucleo28Part014
import Nucleo28Part015
import Nucleo28Part016
import Nucleo28Part017
import Nucleo28Part018
import Nucleo28Part019
import Nucleo28Part020
import Nucleo28Part021
import Nucleo28Part022
import Nucleo28Part023
import Nucleo28Part024
import Nucleo28Part025
import Nucleo28Part026
import Nucleo28Part027
import Nucleo28Part028
import Nucleo28Part029
import Nucleo28Part030
import Nucleo28Part031
import Nucleo28Part032
import Nucleo28Part033
import Nucleo28Part034
import Nucleo28Part035
import Nucleo28Part036
import Nucleo28Part037
import Nucleo28Part038
import Nucleo28Part039
import Nucleo28Part040
import Nucleo28Part041
import Nucleo28Part042
import Nucleo28Part043
import Nucleo28Part044
import Nucleo28Part045
import Nucleo28Part046
import Nucleo28Part047
import Nucleo28Part048
import Nucleo28Part049
import Nucleo28Part050
import Nucleo28Part051
import Nucleo28Part052
import Nucleo28Part053
import Nucleo28Part054
import Nucleo28Part055
import Nucleo28Part056
import Nucleo28Part057
import Nucleo28Part058
import Nucleo28Part059
import Nucleo28Part060
import Nucleo28Part061
import Nucleo28Part062
import Nucleo28Part063
import Nucleo28Part064
import Nucleo28Part065
import Nucleo28Part066
import Nucleo28Part067
import Nucleo28Part068
import Nucleo28Part069
import Nucleo28Part070
import Nucleo28Part071
import Nucleo28Part072
import Nucleo28Part073
import Nucleo28Part074
import Nucleo28Part075
import Nucleo28Part076
import Nucleo28Part077
import Nucleo28Part078
import Nucleo28Part079
import Nucleo28Part080
import Nucleo28Part081
import Nucleo28Part082
import Nucleo28Part083
import Nucleo28Part084
import Nucleo28Part085
import Nucleo28Part086
import Nucleo28Part087
import Nucleo28Part088
import Nucleo28Part089
import Nucleo28Part090
import Nucleo28Part091
import Nucleo28Part092
import Nucleo28Part093
import Nucleo28Part094
import Nucleo28Part095
import Nucleo28Part096
import Nucleo28Part097
import Nucleo28Part098
import Nucleo28Part099
import Nucleo28Part100
import Nucleo28Part101
import Nucleo28Part102

namespace Nucleo28Result
open Erdos142Reduction Erdos142GroupCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def t3 : Tree := .split 8 Nucleo28Part001.tree Nucleo28Part002.tree
private theorem p3 : check 28 t3 1981634104601210719245608951842 144115188075855872=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part001.checked,Nucleo28Part002.checked⟩
private def t2 : Tree := .split 57 Nucleo28Part000.tree t3
private theorem p2 : check 28 t2 1981634104601210719245608951842 0=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part000.checked,p3⟩
private def t8 : Tree := .split 20 Nucleo28Part006.tree Nucleo28Part007.tree
private theorem p8 : check 28 t8 1347808842266027881454419058722 633825302475297946581220720896=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part006.checked,Nucleo28Part007.checked⟩
private def t7 : Tree := .split 8 Nucleo28Part005.tree t8
private theorem p7 : check 28 t7 1347808842266027881454419058722 633825302475297946581220720640=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part005.checked,p8⟩
private def t6 : Tree := .split 71 Nucleo28Part004.tree t7
private theorem p6 : check 28 t6 1347808842266027881454419058722 633825300114114705146398113792=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part004.checked,p7⟩
private def t5 : Tree := .split 42 Nucleo28Part003.tree t6
private theorem p5 : check 28 t5 1347808842266027881454419058722 633825300114114700748351602688=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part003.checked,p6⟩
private def t17 : Tree := .split 65 Nucleo28Part016.tree Nucleo28Part017.tree
private theorem p17 : check 28 t17 1347808804487096018497257349154 633837427742259096296349761537=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part016.checked,Nucleo28Part017.checked⟩
private def t16 : Tree := .split 57 Nucleo28Part015.tree t17
private theorem p16 : check 28 t16 1347808804487096018497257349154 633837427742114981108273905665=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part015.checked,p17⟩
private def t15 : Tree := .split 59 Nucleo28Part014.tree t16
private theorem p15 : check 28 t15 1347808804487096018497257349154 633837427741538520355970482177=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part014.checked,p16⟩
private def t14 : Tree := .split 69 Nucleo28Part013.tree t15
private theorem p14 : check 28 t14 1347808804487096018497257349154 633837427151242709997264830465=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part013.checked,p15⟩
private def t13 : Tree := .split 81 Nucleo28Part012.tree t14
private theorem p13 : check 28 t13 1347808804487096018497257349154 633835009299603480738915418113=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part012.checked,p14⟩
private def t12 : Tree := .split 0 Nucleo28Part011.tree t13
private theorem p12 : check 28 t12 1347808804487096018497257349154 633835009299603480738915418112=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part011.checked,p13⟩
private def t11 : Tree := .split 18 Nucleo28Part010.tree t12
private theorem p11 : check 28 t11 1347808804487096018497257349154 633835009299603480738915155968=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part010.checked,p12⟩
private def t10 : Tree := .split 83 Nucleo28Part009.tree t11
private theorem p10 : check 28 t10 1347808804487096018497257349154 633825337893046563705517506560=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part009.checked,p11⟩
private def t9 : Tree := .split 22 Nucleo28Part008.tree t10
private theorem p9 : check 28 t9 1347808804487096018497257349154 633825337893046563705513312256=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part008.checked,p10⟩
private def t4 : Tree := .split 75 t5 t9
private theorem p4 : check 28 t4 1347808804487096018497257349154 633825300114114700748351602688=true :=
  Bool.and_eq_true_iff.mpr ⟨p5,p9⟩
private def t1 : Tree := .split 99 t2 t4
private theorem p1 : check 28 t1 1347808804487096018497257349154 0=true :=
  Bool.and_eq_true_iff.mpr ⟨p2,p4⟩
private def t21 : Tree := .split 85 Nucleo28Part019.tree Nucleo28Part020.tree
private theorem p21 : check 28 t21 1347189834468029789129291079714 618970019643816037356404736=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part019.checked,Nucleo28Part020.checked⟩
private def t24 : Tree := .split 10 Nucleo28Part022.tree Nucleo28Part023.tree
private theorem p24 : check 28 t24 1357093354781736370576180650018 618970020220276789660876800=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part022.checked,Nucleo28Part023.checked⟩
private def t23 : Tree := .split 20 Nucleo28Part021.tree t24
private theorem p23 : check 28 t23 1357093354781736370576180650018 618970020220276789659828224=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part021.checked,p24⟩
private def t30 : Tree := .split 79 Nucleo28Part028.tree Nucleo28Part029.tree
private theorem p30 : check 28 t30 1347189834467453328376987672610 168978966478759446004588609537=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part028.checked,Nucleo28Part029.checked⟩
private def t32 : Tree := .split 26 Nucleo28Part031.tree Nucleo28Part032.tree
private theorem p32 : check 28 t32 1347189834467453328376987656226 168978966478759446004588625937=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part031.checked,Nucleo28Part032.checked⟩
private def t31 : Tree := .split 4 Nucleo28Part030.tree t32
private theorem p31 : check 28 t31 1347189834467453328376987656226 168978966478759446004588625921=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part030.checked,p32⟩
private def t29 : Tree := .split 14 t30 t31
private theorem p29 : check 28 t29 1347189834467453328376987656226 168978966478759446004588609537=true :=
  Bool.and_eq_true_iff.mpr ⟨p30,p31⟩
private def t28 : Tree := .split 20 Nucleo28Part027.tree t29
private theorem p28 : check 28 t28 1347189834467453328376987656226 168978966478759446004587560961=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part027.checked,p29⟩
private def t27 : Tree := .split 77 Nucleo28Part026.tree t28
private theorem p27 : check 28 t27 1347189834467453328376987656226 168978815363031994175940722689=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part026.checked,p28⟩
private def t26 : Tree := .split 0 Nucleo28Part025.tree t27
private theorem p26 : check 28 t26 1347189834467453328376987656226 168978815363031994175940722688=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part025.checked,p27⟩
private def t25 : Tree := .split 97 Nucleo28Part024.tree t26
private theorem p25 : check 28 t25 1347189834467453328376987656226 10522490334503318988852822016=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part024.checked,p26⟩
private def t22 : Tree := .split 93 t23 t25
private theorem p22 : check 28 t22 1347189834467453328376987656226 618970020220276789659828224=true :=
  Bool.and_eq_true_iff.mpr ⟨p23,p25⟩
private def t20 : Tree := .split 59 t21 t22
private theorem p20 : check 28 t20 1347189834467453328376987656226 618970019643816037356404736=true :=
  Bool.and_eq_true_iff.mpr ⟨p21,p22⟩
private def t19 : Tree := .split 50 Nucleo28Part018.tree t20
private theorem p19 : check 28 t19 1347189834467453328376987656226 618970019642690137449562112=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part018.checked,p20⟩
private def t38 : Tree := .split 67 Nucleo28Part036.tree Nucleo28Part037.tree
private theorem p38 : check 28 t38 1347192252319092557618173976610 3094850098215702504241364996=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part036.checked,Nucleo28Part037.checked⟩
private def t37 : Tree := .split 2 Nucleo28Part035.tree t38
private theorem p37 : check 28 t37 1347192252319092557618173976610 3094850098215702504241364992=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part035.checked,p38⟩
private def t36 : Tree := .split 91 Nucleo28Part034.tree t37
private theorem p36 : check 28 t36 1347192252319092557618173976610 618970019644941954443116544=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part034.checked,p37⟩
private def t35 : Tree := .split 51 Nucleo28Part033.tree t36
private theorem p35 : check 28 t35 1347192252319092557618173976610 618970019642690154629431296=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part033.checked,p36⟩
private def t42 : Tree := .split 75 Nucleo28Part040.tree Nucleo28Part041.tree
private theorem p42 : check 28 t42 1347192252319092557618157199650 10522490333927984153652887552=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part040.checked,Nucleo28Part041.checked⟩
private def t46 : Tree := .split 87 Nucleo28Part044.tree Nucleo28Part045.tree
private theorem p46 : check 28 t46 1347192252614240462797510025250 10522528122083219147669373184=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part044.checked,Nucleo28Part045.checked⟩
private def t45 : Tree := .split 63 Nucleo28Part043.tree t46
private theorem p45 : check 28 t45 1347192252614240462797510025250 10522528112859847110814597376=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part043.checked,p46⟩
private def t44 : Tree := .split 75 Nucleo28Part042.tree t45
private theorem p44 : check 28 t44 1347192252614240462797510025250 10522490333927984153652887808=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part042.checked,p45⟩
private def t48 : Tree := .split 87 Nucleo28Part047.tree Nucleo28Part048.tree
private theorem p48 : check 28 t48 1347192252319092557618157199394 10522490629077015232912556288=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part047.checked,Nucleo28Part048.checked⟩
private def t47 : Tree := .split 50 Nucleo28Part046.tree t48
private theorem p47 : check 28 t47 1347192252319092557618157199394 10522490629075889333005713664=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part046.checked,p48⟩
private def t43 : Tree := .split 68 t44 t47
private theorem p43 : check 28 t43 1347192252319092557618157199394 10522490333927984153652887808=true :=
  Bool.and_eq_true_iff.mpr ⟨p44,p47⟩
private def t41 : Tree := .split 8 t42 t43
private theorem p41 : check 28 t41 1347192252319092557618157199394 10522490333927984153652887552=true :=
  Bool.and_eq_true_iff.mpr ⟨p42,p43⟩
private def t40 : Tree := .split 51 Nucleo28Part039.tree t41
private theorem p40 : check 28 t40 1347192252319092557618157199394 10522490333925732353839202304=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part039.checked,p41⟩
private def t39 : Tree := .split 93 Nucleo28Part038.tree t40
private theorem p39 : check 28 t39 1347192252319092557618157199394 618970019642690154646208512=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part038.checked,p40⟩
private def t34 : Tree := .split 24 t35 t39
private theorem p34 : check 28 t34 1347192252319092557618157199394 618970019642690154629431296=true :=
  Bool.and_eq_true_iff.mpr ⟨p35,p39⟩
private def t53 : Tree := .split 28 Nucleo28Part051.tree Nucleo28Part052.tree
private theorem p53 : check 28 t53 1347344576972364000895243919394 621387871281919413045952513=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part051.checked,Nucleo28Part052.checked⟩
private def t54 : Tree := .split 62 Nucleo28Part053.tree Nucleo28Part054.tree
private theorem p54 : check 28 t54 1347189834467453328360881528866 776130376192591947408343041=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part053.checked,Nucleo28Part054.checked⟩
private def t52 : Tree := .split 87 t53 t54
private theorem p52 : check 28 t52 1347189834467453328360881528866 621387871281919413045952513=true :=
  Bool.and_eq_true_iff.mpr ⟨p53,p54⟩
private def t51 : Tree := .split 26 Nucleo28Part050.tree t52
private theorem p51 : check 28 t51 1347189834467453328360881528866 621387871281919412978843649=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part050.checked,p52⟩
private def t60 : Tree := .split 66 Nucleo28Part059.tree Nucleo28Part060.tree
private theorem p60 : check 28 t60 1347189834467453328359808835618 10524908186141422915304816897=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part059.checked,Nucleo28Part060.checked⟩
private def t59 : Tree := .split 59 Nucleo28Part058.tree t60
private theorem p59 : check 28 t59 1347189834467453328359808835618 10524908185564962163001393409=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part058.checked,p60⟩
private def t58 : Tree := .split 39 Nucleo28Part057.tree t59
private theorem p58 : check 28 t58 1347189834467453328359808835618 10524908185564961613245579521=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part057.checked,p59⟩
private def t57 : Tree := .split 8 Nucleo28Part056.tree t58
private theorem p57 : check 28 t57 1347189834467453328359808835618 10524908185564961613245579265=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part056.checked,p58⟩
private def t56 : Tree := .split 93 Nucleo28Part055.tree t57
private theorem p56 : check 28 t56 1347189834467453328359808835618 621387871281919414052585473=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part055.checked,p57⟩
private def t65 : Tree := .split 68 Nucleo28Part063.tree Nucleo28Part064.tree
private theorem p65 : check 28 t65 1357248097286647043093363171362 621538987009371251290406913=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part063.checked,Nucleo28Part064.checked⟩
private def t64 : Tree := .split 33 Nucleo28Part062.tree t65
private theorem p64 : check 28 t64 1357248097286647043093363171362 621538987009371242700472321=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part062.checked,p65⟩
private def t69 : Tree := .split 85 Nucleo28Part068.tree Nucleo28Part069.tree
private theorem p69 : check 28 t69 1357093354781736370559000780834 40390362749061219773156687873=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part068.checked,Nucleo28Part069.checked⟩
private def t68 : Tree := .split 53 Nucleo28Part067.tree t69
private theorem p68 : check 28 t68 1357093354781736370559000780834 40390362749052212573901946881=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part067.checked,p69⟩
private def t67 : Tree := .split 95 Nucleo28Part066.tree t68
private theorem p67 : check 28 t67 1357093354781736370559000780834 776281491920043777129971713=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part066.checked,p68⟩
private def t66 : Tree := .split 26 Nucleo28Part065.tree t67
private theorem p66 : check 28 t66 1357093354781736370559000780834 776281491920043777062862849=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part065.checked,p67⟩
private def t63 : Tree := .split 87 t64 t66
private theorem p63 : check 28 t63 1357093354781736370559000780834 621538987009371242700472321=true :=
  Bool.and_eq_true_iff.mpr ⟨p64,p66⟩
private def t62 : Tree := .split 77 Nucleo28Part061.tree t63
private theorem p62 : check 28 t62 1357093354781736370559000780834 621387871281919414053634049=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part061.checked,p63⟩
private def t74 : Tree := .split 79 Nucleo28Part072.tree Nucleo28Part073.tree
private theorem p74 : check 28 t74 1347344576972364000894170177826 10524908185564961690556039169=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part072.checked,Nucleo28Part073.checked⟩
private def t73 : Tree := .split 36 Nucleo28Part071.tree t74
private theorem p73 : check 28 t73 1347344576972364000894170177826 10524908185564961621836562433=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part071.checked,p74⟩
private def t72 : Tree := .split 33 Nucleo28Part070.tree t73
private theorem p72 : check 28 t72 1347344576972364000894170177826 10524908185564961613246627841=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part070.checked,p73⟩
private def t78 : Tree := .split 26 Nucleo28Part076.tree Nucleo28Part077.tree
private theorem p78 : check 28 t78 1347189834467453328394167525666 10679653051658875582431641601=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part076.checked,Nucleo28Part077.checked⟩
private def t79 : Tree := .split 51 Nucleo28Part078.tree Nucleo28Part079.tree
private theorem p79 : check 28 t79 1347189834467453328359807787298 10679653051658875616791379969=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part078.checked,Nucleo28Part079.checked⟩
private def t77 : Tree := .split 35 t78 t79
private theorem p77 : check 28 t77 1347189834467453328359807787298 10679653051658875582431641601=true :=
  Bool.and_eq_true_iff.mpr ⟨p78,p79⟩
private def t76 : Tree := .split 71 Nucleo28Part075.tree t77
private theorem p76 : check 28 t76 1347189834467453328359807787298 10679650690475634147609034753=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part075.checked,p77⟩
private def t75 : Tree := .split 14 Nucleo28Part074.tree t76
private theorem p75 : check 28 t75 1347189834467453328359807787298 10679650690475634147609018369=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part074.checked,p76⟩
private def t71 : Tree := .split 87 t72 t75
private theorem p71 : check 28 t71 1347189834467453328359807787298 10524908185564961613246627841=true :=
  Bool.and_eq_true_iff.mpr ⟨p72,p75⟩
private def t82 : Tree := .split 99 Nucleo28Part081.tree Nucleo28Part082.tree
private theorem p82 : check 28 t82 1347189834467454454259714629666 10524908185567213413060313345=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part081.checked,Nucleo28Part082.checked⟩
private def t81 : Tree := .split 51 Nucleo28Part080.tree t82
private theorem p81 : check 28 t81 1347189834467454454259714629666 10524908185564961613246628097=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part080.checked,p82⟩
private def t86 : Tree := .split 59 Nucleo28Part085.tree Nucleo28Part086.tree
private theorem p86 : check 28 t86 1347189834467453328359807787058 10524908333140040102896992513=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part085.checked,Nucleo28Part086.checked⟩
private def t85 : Tree := .split 67 Nucleo28Part084.tree t86
private theorem p85 : check 28 t85 1347189834467453328359807787058 10524908185566087513220579585=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part084.checked,p86⟩
private def t84 : Tree := .split 26 Nucleo28Part083.tree t85
private theorem p84 : check 28 t84 1347189834467453328359807787058 10524908185566087513153470721=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part083.checked,p85⟩
private def t88 : Tree := .split 26 Nucleo28Part087.tree Nucleo28Part088.tree
private theorem p88 : check 28 t88 1347189835057749138718513438754 10524908185566087513153470737=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part087.checked,Nucleo28Part088.checked⟩
private def t91 : Tree := .split 66 Nucleo28Part089.tree Nucleo28Part090.tree
private theorem p91 : check 28 t91 1349665714693598041499282448418 10524908775861897871859122449=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part089.checked,Nucleo28Part090.checked⟩
private def t93 : Tree := .split 33 Nucleo28Part092.tree Nucleo28Part093.tree
private theorem p93 : check 28 t93 1349665714546024088909606035490 10524909218583755640888361233=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part092.checked,Nucleo28Part093.checked⟩
private def t92 : Tree := .split 68 Nucleo28Part091.tree t93
private theorem p92 : check 28 t92 1349665714546024088909606035490 10524908923435850461535535377=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part091.checked,p93⟩
private def t90 : Tree := .split 67 t91 t92
private theorem p90 : check 28 t90 1349665714546024088909606035490 10524908775861897871859122449=true :=
  Bool.and_eq_true_iff.mpr ⟨p91,p92⟩
private def t95 : Tree := .split 36 Nucleo28Part094.tree Nucleo28Part095.tree
private theorem p95 : check 28 t95 1347189834467453328359874895906 13000788854432658421657370897=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part094.checked,Nucleo28Part095.checked⟩
private def t97 : Tree := .split 14 Nucleo28Part096.tree Nucleo28Part097.tree
private theorem p97 : check 28 t97 1347189872246385191316969496610 13000788854432658421724479761=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part096.checked,Nucleo28Part097.checked⟩
private def t101 : Tree := .split 79 Nucleo28Part101.tree Nucleo28Part102.tree
private theorem p101 : check 28 t101 1347189834467453328359807787042 13000826780938478370904080657=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part101.checked,Nucleo28Part102.checked⟩
private def t100 : Tree := .split 67 Nucleo28Part100.tree t101
private theorem p100 : check 28 t100 1347189834467453328359807787042 13000826633364525781227667729=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part100.checked,p101⟩
private def t99 : Tree := .split 42 Nucleo28Part099.tree t100
private theorem p99 : check 28 t99 1347189834467453328359807787042 13000826633364521383181156625=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part099.checked,p100⟩
private def t98 : Tree := .split 32 Nucleo28Part098.tree t99
private theorem p98 : check 28 t98 1347189834467453328359807787042 13000826633364521378886189329=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part098.checked,p99⟩
private def t96 : Tree := .split 75 t97 t98
private theorem p96 : check 28 t96 1347189834467453328359807787042 13000788854432658421724479761=true :=
  Bool.and_eq_true_iff.mpr ⟨p97,p98⟩
private def t94 : Tree := .split 26 t95 t96
private theorem p94 : check 28 t94 1347189834467453328359807787042 13000788854432658421657370897=true :=
  Bool.and_eq_true_iff.mpr ⟨p95,p96⟩
private def t89 : Tree := .split 91 t90 t94
private theorem p89 : check 28 t89 1347189834467453328359807787042 10524908775861897871859122449=true :=
  Bool.and_eq_true_iff.mpr ⟨p90,p94⟩
private def t87 : Tree := .split 69 t88 t89
private theorem p87 : check 28 t87 1347189834467453328359807787042 10524908185566087513153470737=true :=
  Bool.and_eq_true_iff.mpr ⟨p88,p89⟩
private def t83 : Tree := .split 4 t84 t87
private theorem p83 : check 28 t83 1347189834467453328359807787042 10524908185566087513153470721=true :=
  Bool.and_eq_true_iff.mpr ⟨p84,p87⟩
private def t80 : Tree := .split 50 t81 t83
private theorem p80 : check 28 t80 1347189834467453328359807787042 10524908185564961613246628097=true :=
  Bool.and_eq_true_iff.mpr ⟨p81,p83⟩
private def t70 : Tree := .split 8 t71 t80
private theorem p70 : check 28 t70 1347189834467453328359807787042 10524908185564961613246627841=true :=
  Bool.and_eq_true_iff.mpr ⟨p71,p80⟩
private def t61 : Tree := .split 93 t62 t70
private theorem p61 : check 28 t61 1347189834467453328359807787042 621387871281919414053634049=true :=
  Bool.and_eq_true_iff.mpr ⟨p62,p70⟩
private def t55 : Tree := .split 20 t56 t61
private theorem p55 : check 28 t55 1347189834467453328359807787042 621387871281919414052585473=true :=
  Bool.and_eq_true_iff.mpr ⟨p56,p61⟩
private def t50 : Tree := .split 30 t51 t55
private theorem p50 : check 28 t50 1347189834467453328359807787042 621387871281919412978843649=true :=
  Bool.and_eq_true_iff.mpr ⟨p51,p55⟩
private def t49 : Tree := .split 0 Nucleo28Part049.tree t50
private theorem p49 : check 28 t49 1347189834467453328359807787042 621387871281919412978843648=true :=
  Bool.and_eq_true_iff.mpr ⟨Nucleo28Part049.checked,p50⟩
private def t33 : Tree := .split 81 t34 t49
private theorem p33 : check 28 t33 1347189834467453328359807787042 618970019642690154629431296=true :=
  Bool.and_eq_true_iff.mpr ⟨p34,p49⟩
private def t18 : Tree := .split 34 t19 t33
private theorem p18 : check 28 t18 1347189834467453328359807787042 618970019642690137449562112=true :=
  Bool.and_eq_true_iff.mpr ⟨p19,p33⟩
private def t0 : Tree := .split 89 t1 t18
private theorem p0 : check 28 t0 1347189834467453328359807787042 0=true :=
  Bool.and_eq_true_iff.mpr ⟨p1,p18⟩

def core : Finset G := {1, -1, 5, -5, 13, -13, 21, -21, 23, -23, 25, -25}
theorem upper {A : Finset G} (good : Free A) (contains : core ⊆ A) : A.card≤28 := by
  have mem : ∀ z : G, (1347189834467453328359807787042 : ℕ).testBit z.val=true → z∈core := by decide +kernel
  exact sound t0 (fun z hz => contains (mem z hz)) (by simp) good p0

#print axioms upper

private def witness : Finset G := Finset.univ.filter (fun z : G => (1518644539468505025510383820850 : ℕ).testBit z.val=true)
theorem exact_capacity : IsGreatest {n : ℕ | ∃ A : Finset G, core⊆A ∧ Free A ∧ A.card=n} 28 := by
  constructor
  · refine ⟨witness,by decide +kernel,?_,by decide +kernel⟩
    unfold Free
    decide +kernel
  · rintro _ ⟨A,h,g,rfl⟩
    exact upper g h

#print axioms exact_capacity
end Nucleo28Result
