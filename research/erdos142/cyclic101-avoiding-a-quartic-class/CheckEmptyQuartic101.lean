import LivroDeCoberturaQuartica101
import Init.Data.ByteArray.Extra

/-! Read untrusted split trees and colour sheets. All geometry and every
covered word are checked by the proved predicate in LivroDeCoberturaQuartica101.
Files are concatenations of full-domain APC1 records for one chosen anchor. -/
open Erdos142EmptyLedger Erdos142Packed Erdos142ParallelColors
open Erdos142QuarterAtlas
set_option maxRecDepth 90000
private instance : Inhabited Cases := ⟨.stop⟩

private def readExactly (f : IO.FS.Handle) (n : Nat) (allowEOF := false) : IO (Option ByteArray) := do
  let mut result := ByteArray.emptyWithCapacity n
  while result.size<n do
    let part ← f.read (min (n-result.size) (1024*1024)).toUSize
    if part.isEmpty then
      if allowEOF && result.isEmpty then return none
      throw (IO.userError "incomplete binary record")
    result := result ++ part
  return some result

private def number32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat ||| (b[i+1]!.toNat <<< 8) ||| (b[i+2]!.toNat <<< 16) ||| (b[i+3]!.toNat <<< 24)

private partial def number (b : ByteArray) (i units : Nat) : Nat :=
  if units=0 then 0 else if units=1 then (b.extract i (i+8)).toUInt64LE!.toNat else
    let cut := units/2
    number b i cut ||| (number b (i+8*cut) (units-cut) <<< (64*cut))

private def casesOf (tree : ByteArray) (leaves : Nat) : Except String Cases := do
  let mut stack : Array Cases := #[]
  let mut stops := 0
  for i in [:tree.size] do
    let site := tree[tree.size-1-i]!.toNat
    if site=255 then
      stack := stack.push .stop
      stops := stops+1
    else
      if site≥101 || stack.size<2 then throw "invalid branch"
      let yes := stack.back!
      stack := stack.pop
      let no := stack.back!
      stack := stack.pop
      stack := stack.push (.fork 0 site yes no)
  if stack.size != 1 || stops != leaves then throw "wrong leaf count"
  return stack.back!

private structure Root where
  word : Nat
  leaves : Nat
  cases : Cases
  colours : Sheet

private def nextRoot (f : IO.FS.Handle) : IO (Option Root) := do
  let some header ← readExactly f 20 true | return none
  let w := number32 header 4
  let n := number32 header 8
  let cols := number32 header 16
  if number32 header 0 != 0x31435041 || number32 header 12 != 1 || w≥2^25 ||
      n=0 || n>2000000 || cols>6 then throw (IO.userError "invalid full-domain certificate header")
  let some tree ← readExactly f (2*n-1) | throw (IO.userError "missing branches")
  let cases ← IO.ofExcept (casesOf tree n)
  let width := 16*n
  let some data ← readExactly f ((cols+1)*width) | throw (IO.userError "missing sheet")
  return some ⟨w,n,cases,⟨number data 0 (2*n),(List.range cols).map fun i =>
    number data ((i+1)*width) (2*n)⟩⟩

private def readFile (expected : Vector Nat 128) (j : Fin 3) (path : System.FilePath) (acc : Register j) : IO (Register j) :=
  IO.FS.withFile path .read fun handle => do
    let mut result := acc
    let mut count := 0
    let mut leaves := 0
    repeat
      let some item ← nextRoot handle | break
      let p := item.word/2^18
      if h : p<128 then
        if result.pages[p].testBit (item.word%2^18) then throw (IO.userError s!"duplicate word {item.word}")
        unless expected[p].testBit (item.word%2^18) do throw (IO.userError s!"noncatalogue word {item.word}")
        if ok : fast j item.word item.cases item.colours=true then
          result := record result item.word ⟨p,h⟩ rfl (fast_sound ok)
        else throw (IO.userError s!"invalid certificate for anchor {j.val}, word {item.word}")
      else throw (IO.userError "invalid page index")
      count := count+1
      leaves := leaves+item.leaves
      if count%2000=0 then
        IO.println s!"anchor {j.val}: {count} words, {leaves} checked leaves"
        (← IO.getStdout).flush
    if count=0 then throw (IO.userError "empty input")
    IO.println s!"anchor {j.val}: accepted {count} words, {leaves} leaves"
    return result

private def checkAnchor (expected : Vector Nat 128) (j : Fin 3) (p : System.FilePath) : IO (Register j) := do
  let z ← readFile expected j p (blank j)
  unless ready z do throw (IO.userError s!"missing required words for anchor {j.val}")
  return z

def main (args : List String) : IO Unit := do
  let expected := Vector.ofFn (n:=128) (fun p => required10 p.val)
  match args with
  | ["--all",a,b,c] =>
    let z₀ ← checkAnchor expected 0 a
    let z₁ ← checkAnchor expected 1 b
    let z₂ ← checkAnchor expected 2 c
    let book : (j : Fin 3) → Register j :=
      Fin.cases z₀ (Fin.cases z₁ (Fin.cases z₂ (fun i => Fin.elim0 i)))
    if verified : ∀j : Fin 3,ready (book j)=true then
      have _maximum := max_of_ready book verified
      IO.println "All three catalogues covered. The maximum outside the fixed quartic coset is 30."
    else throw (IO.userError "incomplete joint register")
  | "--part" :: a :: files =>
    let some j := a.toNat? | throw (IO.userError "invalid anchor")
    if h : j<3 then
      if files.isEmpty then throw (IO.userError "expected at least one certificate file")
      let mut book := blank ⟨j,h⟩
      for f in files do book ← readFile expected ⟨j,h⟩ f book
      IO.println "Partial coverage. All submitted trees for this anchor passed."
    else throw (IO.userError "anchor must be 0, 1 or 2")
  | _ => throw (IO.userError "expected --part ANCHOR FILE... or --all FILE0 FILE1 FILE2")
