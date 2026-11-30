import FechoDasFatiasAfins101
import LivroDeClassificacao101
import Init.Data.ByteArray.Extra

/-! Replay binary search trees, including their explicit 31-point leaves.
Lookup produces candidate affine parameters. The checked predicate verifies
those parameters and their required position in the decision tree. -/
open Erdos142ClassifiedForest Erdos142Packed Erdos142ParallelColors
open Erdos142Reduction Erdos142Classes Erdos142QuarterForest
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

private instance : Inhabited Cases := ⟨.stop⟩

private def readBytes (f : IO.FS.Handle) (n : Nat) (allowEOF := false) : IO (Option ByteArray) := do
  let mut result := ByteArray.emptyWithCapacity n
  while result.size<n do
    let part ← f.read (min (n-result.size) (1024*1024)).toUSize
    if part.isEmpty then
      if allowEOF && result.isEmpty then return none
      throw (IO.userError "truncated certificate")
    result := result ++ part
  return some result

private def number32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat ||| (b[i+1]!.toNat <<< 8) ||| (b[i+2]!.toNat <<< 16) ||| (b[i+3]!.toNat <<< 24)

private partial def word (b : ByteArray) (i limbs : Nat) : Nat :=
  if limbs=0 then 0 else if limbs=1 then (b.extract i (i+8)).toUInt64LE!.toNat
  else
    let lo := limbs/2
    word b i lo ||| (word b (i+8*lo) (limbs-lo) <<< (64*lo))

private def parseCases (bytes : ByteArray) (leaves : Nat) : Except String Cases := do
  let mut stack : Array Cases := #[]
  let mut tips := 0
  for off in [:bytes.size] do
    let x := bytes[bytes.size-1-off]!.toNat
    if x=255 || x=254 then
      tips := tips+1
      stack := stack.push .stop
    else
      if x≥101 || stack.size<2 then throw "invalid branching tree"
      let yes := stack.back!
      stack := stack.pop
      let no := stack.back!
      stack := stack.pop
      stack := stack.push (.fork 0 x yes no)
  if stack.size != 1 || tips != leaves then throw "wrong terminal count"
  return stack.back!

private structure Model where
  index : Fin 16
  slope : G
  shift : G

private abbrev Index := Std.HashMap Nat Model

private def models : Index := Id.run do
  let mut result : Index := {}
  let field := 2^101-1
  for i in List.finRange 16 do
    let points : List Nat := (List.range 101).filter fun (x : Nat) => decide ((x:G)∈representative i)
    for u in [1:101] do
      let mut bits := points.foldl (fun (acc : Nat) x => acc ||| (1 <<< (u*x%101))) 0
      for v in [:101] do
        result := result.insert bits ⟨i,(u:G),(v:G)⟩
        bits := ((bits <<< 1) &&& field) ||| (bits >>> 100)
  return result

private structure Item where
  root : Nat
  tips : Nat
  forest : Forest
  mode : Nat
  wide : Sheet
  narrow : Sheet
  tags : List Tag

private def next (stream : IO.FS.Handle) (index : Index) : IO (Option Item) := do
  let some header ← readBytes stream 20 true | return none
  if number32 header 0 != 0x31435041 then throw (IO.userError "invalid record signature")
  let w := number32 header 4
  let n := number32 header 8
  let scope := number32 header 12
  let count := number32 header 16
  if w≥2^25 || n=0 || n>2000000 || scope>2 || count>6 then throw (IO.userError "invalid record dimensions")
  let some tree ← readBytes stream (2*n-1) | throw (IO.userError "missing tree")
  let cases ← IO.ofExcept (parseCases tree n)
  let block := 16*n
  let some data ← readBytes stream (block*((if scope=0 then 2 else 1)+count)) |
    throw (IO.userError "missing color sheets")
  let all := fence n 101
  let mode := if scope=0 then word data 0 (2*n) else if scope=1 then all else 0
  let offset := if scope=0 then block else 0
  let mut row := 0
  let mut tags : List Tag := []
  for j in [:tree.size] do
    let mark := tree[j]!.toNat
    if mark=254 then
      let bits := word data (offset+16*row) 2
      let some m := index[bits]? | throw (IO.userError s!"unrecognized completion at {w}/{row}")
      tags := ⟨row,bits,m.index,m.slope,m.shift⟩ :: tags
    if mark≥254 then row := row+1
  if row != n then throw (IO.userError "wrong row count")
  let possible := word data offset (2*n) &&& (all ^^^ marked tags)
  let wide := possible &&& mode
  let planes := (List.range count).map fun k => word data (offset+(k+1)*block) (2*n)
  return some ⟨w,n,.root w cases,mode,⟨wide,planes⟩,⟨possible ^^^ wide,planes⟩,tags⟩

private def collect (path : System.FilePath) (index : Index) (acc : Register 30 17) : IO (Register 30 17) :=
  IO.FS.withFile path .read fun stream => do
    let mut result := acc
    let mut roots := 0
    let mut leaves := 0
    let mut exacts := 0
    let start ← IO.monoMsNow
    repeat
      let some e ← next stream index | break
      let page := e.root/2^18
      if bound : page<128 then
        if result.masks[page].testBit (e.root%2^18) then throw (IO.userError s!"duplicate word {e.root}")
        if ok : accepts (forestLayout e.forest) e.mode e.wide e.narrow e.tags 30 17=true then
          result := register result ⟨page,bound⟩ e.forest (accepts_sound ok)
        else throw (IO.userError s!"invalid search certificate at {e.root}")
      else throw (IO.userError "invalid page")
      roots := roots+1
      leaves := leaves+e.tips
      exacts := exacts+e.tags.length
      if roots%100=0 then
        IO.println s!"{path.fileName.getD ""}: checked {roots} roots, {leaves} leaves, {exacts} explicit models"
        (← IO.getStdout).flush
    if roots=0 then throw (IO.userError "empty certificate")
    IO.println s!"{path.fileName.getD ""}: accepted {roots} roots, {leaves} leaves, {exacts} explicit models in {(← IO.monoMsNow)-start} ms"
    return result


private def positiveWords : List Nat := [
  11055, 18863, 19771, 22425, 27961, 34553, 35261, 35517, 35577, 39889, 42237,
  42961, 43407, 50131, 51435, 51961, 56583, 72121, 79077, 87875, 87897, 92611,
  93229, 94365, 100297, 100575, 108361, 109459, 112265, 112521, 115667, 120197, 127079,
  140015, 144617, 146321, 146329, 147219, 149209, 149331, 153931, 154441, 154443, 164799,
  166133, 166253, 173005, 174029, 174189, 181067, 182603, 183051, 183107, 183115, 186211,
  186699, 187211, 189639, 191315, 198775, 199411, 200079, 200355, 200591, 203061, 204339,
  205039, 205359, 205423, 205551, 205769, 208037, 208657, 208665, 209071, 211507, 211715,
  213111, 213455, 213535, 213863, 214233, 214867, 218165, 218393, 223795, 230117, 230121,
  230871, 235169, 238215, 238255, 238281, 240925, 241171, 241293, 241827, 242707, 247109,
  251021, 256195, 256913, 264671, 267671, 272029, 272447, 278719, 280301, 281767, 284119,
  284145, 286219, 289415, 291795, 292195, 298643, 300429, 302897, 304365, 305769, 305771,
  311931, 313523, 313915, 314795, 314893, 321971, 324807, 337857, 338913, 341923, 346085,
  347399, 348977, 353123, 372835, 373027, 373665, 394985, 396205, 398543, 398841, 399691,
  406299, 406873, 411353, 415081, 415337, 415371, 416011, 416067, 416075, 416585, 416587,
  419101, 428973, 436777, 437811, 442145, 444683, 445195, 445965, 447249, 448579, 448779,
  449291, 452899, 463411, 468769, 478769, 495765, 533167, 545111, 545675, 546247, 546763,
  551651, 557805, 559853, 560081, 563685, 564177, 566225, 567249, 568237, 568273, 569125,
  572369, 575053, 577159, 577161, 577415, 579491, 583137, 583397, 584077, 584169, 584229,
  584873, 588041, 588057, 588185, 596335, 607053, 607069, 610757, 616523, 616681, 616731,
  616779, 616859, 618883, 620773, 621613, 623961, 624465, 627923, 632649, 634385, 634641,
  639503, 642181, 645257, 649355, 651843, 658973, 661807, 664111, 664303, 664529, 675715,
  680139, 680395, 686691, 690787, 691043, 693479, 696209, 722531, 729327, 729647, 729711,
  737903, 738889, 738925, 738927, 750617, 750621, 756877, 770855, 771461, 772495, 797325,
  800585, 803555, 804555, 807135, 809625, 821643, 829321, 829341, 836743, 837195, 837289,
  837843, 837849, 840839, 844519, 857363, 864803, 870503, 886311, 894115, 934607, 939143,
  940689, 952103, 952231, 952473, 960033, 961305, 971911, 1034769, 1040931, 1083249, 1084251,
  1084327, 1085209, 1086663, 1088807, 1091855, 1092419, 1092915, 1093401, 1093427, 1097393, 1099373,
  1099727, 1099867, 1099979, 1100615, 1101711, 1103961, 1108807, 1110159, 1116319, 1116635, 1117109,
  1118639, 1118677, 1119651, 1119673, 1119733, 1120091, 1121575, 1121827, 1122099, 1124667, 1125651,
  1125943, 1127559, 1131101, 1131353, 1131939, 1132091, 1132323, 1132377, 1132451, 1134931, 1135571,
  1135989, 1136035, 1137435, 1148781, 1151819, 1152217, 1152455, 1152595, 1153811, 1155773, 1156681,
  1156771, 1156937, 1157773, 1168083, 1168339, 1168707, 1172259, 1172277, 1172279, 1176369, 1184935,
  1186965, 1189549, 1189621, 1190335, 1190513, 1197785, 1202503, 1214555, 1215341, 1215635, 1219021,
  1223087, 1224869, 1225009, 1227057, 1235225, 1235737, 1241539, 1243939, 1248037, 1250469, 1251639,
  1255599, 1259177, 1263299, 1265961, 1266071, 1279737, 1281171, 1283239, 1287141, 1302859, 1322777,
  1323833, 1326521, 1328593, 1328947, 1328953, 1329105, 1329691, 1335759, 1336689, 1336739, 1337107,
  1346841, 1352861, 1355657, 1357193, 1359537, 1360665, 1363747, 1364881, 1368657, 1372357, 1373381,
  1373383, 1382485, 1391665, 1391761, 1391921, 1427667, 1434163, 1438099, 1456953, 1459913, 1459921,
  1459929, 1460761, 1460763, 1460825, 1481521, 1486377, 1486393, 1506083, 1527345, 1542727, 1544467,
  1545351, 1553171, 1604241, 1610067, 1610075, 1615181, 1616143, 1624237, 1624531, 1625261, 1626387,
  1626577, 1632745, 1636809, 1646353, 1656393, 1656407, 1656613, 1657299, 1660499, 1661197, 1662737,
  1664201, 1668301, 1669577, 1676763, 1677781, 1680457, 1696233, 1700297, 1702345, 1713865, 1715143,
  1721493, 1726091, 1751205, 1751269, 1792271, 1792295, 1823879, 1824913, 1861865, 1877061, 1877097,
  1877205, 1879453, 1881369, 1904407, 1916049, 1936663, 2238607, 2238971, 2242843, 2245843, 2245973,
  2248585, 2253717, 2254677, 2263221, 2264205, 2267289, 2267317, 2272233, 2280589, 2287429, 2288453,
  2290761, 2299317, 2300197, 2302543, 2302573, 2302575, 2303559, 2303565, 2303591, 2303593, 2303597,
  2312155, 2313179, 2317609, 2329237, 2331813, 2331933, 2332085, 2333337, 2344549, 2344589, 2352741,
  2378203, 2381139, 2385369, 2386283, 2389165, 2394553, 2394557, 2405785, 2433829, 2454371, 2503033,
  2508685, 2509963, 2511215, 2513225, 2513227, 2516307, 2519387, 2520345, 2520403, 2704983, 2706277,
  2708307, 2763363, 2772621, 2804633, 2843747, 2844259, 2845283, 2959203, 3295833, 3297993, 3313317,
  3313325, 3320181, 3320973, 3321017, 3369275, 3452345, 3459369, 3590441, 3756499, 3758931, 3841189,
  3885865, 3978393, 4925029]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a binary forest for the 564 starting words")
  let lookup := models
  unless lookup.size=161600 do throw (IO.userError "incomplete affine index")
  let acc ← collect file lookup (blank 30 17)
  unless Erdos142PositiveSlices.covers acc positiveWords do
    throw (IO.userError "missing a required positive starting word")
  IO.println s!"All {positiveWords.length} required quartic words covered. The affine recognition theorem applies to each of their eligible placements."
