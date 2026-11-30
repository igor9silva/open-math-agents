import RodadasComCache101
import CoberturaDeQuadradosExecutavel
import CoberturaDosVinteEDoisQuadrados
import Init.Data.ByteArray.Extra

/-! Decode a binary certificate into the same proof-backed entry and ledger
as the JSON verifier. All acceptance decisions use the same Lean predicate. -/
open Erdos142Streaming Erdos142Packed Erdos142ParallelColors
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
    if x=255 then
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

private def readEntry (stream : IO.FS.Handle) : IO (Option (Nat × Nat × Entry)) := do
  let some header ← readBytes stream 20 true | return none
  if number32 header 0 != 0x31435041 then throw (IO.userError "invalid record signature")
  let w := number32 header 4
  let n := number32 header 8
  let scope := number32 header 12
  let count := number32 header 16
  if w≥2^25 || n=0 || n>250000 || scope>2 || count>6 then throw (IO.userError "invalid record dimensions")
  let some tree ← readBytes stream (2*n-1) | throw (IO.userError "missing tree")
  let c ← IO.ofExcept (parseCases tree n)
  let block := 16*n
  let some data ← readBytes stream (block*((if scope=0 then 2 else 1)+count)) |
    throw (IO.userError "missing color sheets")
  let mode := if scope=0 then word data 0 (2*n) else if scope=1 then fence n 101 else 0
  let offset := if scope=0 then block else 0
  let can := word data offset (2*n)
  let wide := can &&& mode
  let planes := (List.range count).map (fun k => word data (offset+(k+1)*block) (2*n))
  return some (w,n,⟨.root w c,mode,⟨wide,planes⟩,⟨can ^^^ wide,planes⟩⟩)

private def process (m k : Nat) (path : System.FilePath) : IO (Ledger m k) := do
  IO.FS.withFile path .read fun f => do
    let mut acc := empty m k
    let mut roots := 0
    let mut leaves := 0
    let mut decodeMs := 0
    let start ← IO.monoMsNow
    repeat
      let before ← IO.monoMsNow
      let some (w,n,e) ← readEntry f | break
      decodeMs := decodeMs+((← IO.monoMsNow)-before)
      let page := w/2^18
      if h : page<128 then
        if acc.masks[page].testBit (w%2^18) then throw (IO.userError s!"duplicate word {w}")
        if ok : checksFast e m k=true then
          acc := record acc ⟨page,h⟩ (guardOf e m k page (by rwa [←checksFast_eq]))
        else throw (IO.userError s!"certificate rejected for word {w}")
      else throw (IO.userError "invalid page")
      roots := roots+1
      leaves := leaves+n
      if roots%200=0 then
        IO.println s!"{path.fileName.getD ""}: checked {roots} roots, {leaves} leaves in {(← IO.monoMsNow)-start} ms"
        (← IO.getStdout).flush
    if roots=0 then throw (IO.userError "empty certificate")
    IO.println s!"{path.fileName.getD ""}: accepted {roots} roots, {leaves} leaves in {(← IO.monoMsNow)-start} ms, including {decodeMs} ms decoding"
    return acc

private def many (m k : Nat) (files : List String) : IO (Ledger m k) := do
  if files.isEmpty || files.length>8 then throw (IO.userError "expected one to eight inputs")
  let jobs ← files.mapM fun f => IO.asTask (process m k f) .dedicated
  let mut acc := empty m k
  for job in jobs do
    let part ← IO.ofExcept job.get
    unless (List.finRange 128).all (fun p => acc.masks[p.val] &&& part.masks[p.val]==0) do
      throw (IO.userError "overlapping streams")
    acc := combine acc part
  return acc

def main (args : List String) : IO Unit := do
  match args with
  | "25" :: files =>
    let acc ← many 29 24 files
    unless covers acc Erdos142DenseThirteen.required do throw (IO.userError "missing quartic words at threshold 13")
    IO.println "All normalized words covered: 25 square points imply size at most 29."
  | "24" :: files =>
    let acc ← many 30 23 files
    unless covers acc Erdos142QuarterAtlas.bitmap12 do throw (IO.userError "missing quartic words at threshold 12")
    IO.println "All normalized words covered: 24 square points imply size at most 30."
  | "23" :: files =>
    let acc ← many 30 22 files
    unless covers acc Erdos142QuarterAtlas.bitmap12 do throw (IO.userError "missing quartic words at threshold 12")
    IO.println "All normalized words covered: 23 square points imply size at most 30."
  | "22" :: files =>
    let acc ← many 30 21 files
    unless covers acc Erdos142TwentyTwoSquares.otherRequired do
      throw (IO.userError "missing a non-exceptional quartic word at threshold 11")
    IO.println "Every normalized quartic word outside the five explicit words is excluded at 22 squares."
  | _ => throw (IO.userError "supply square quota 22, 23, 24 or 25 followed by one to eight certificate streams")
