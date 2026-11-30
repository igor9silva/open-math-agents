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

def main (args : List String) : IO Unit := do
  let cmd::files := args | throw (IO.userError "expected --part or --all and certificate files")
  unless (cmd=="--part" || cmd=="--all") && !files.isEmpty do
    throw (IO.userError "expected --part or --all and certificate files")
  let index := models
  if index.size != 161600 then throw (IO.userError "incomplete affine lookup table")
  let mut acc := blank 30 17
  for file in files do
    acc ← collect file index acc
  if cmd=="--all" then
    unless complete acc do throw (IO.userError "missing required canonical roots")
    IO.println "All canonical starting words covered. The global maximum is 31 and all optimal sets belong to the sixteen certified affine classes."
  else
    IO.println "Partial coverage only. The specified search trees passed."
