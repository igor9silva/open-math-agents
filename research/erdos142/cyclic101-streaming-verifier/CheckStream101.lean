import RodadasComCache101
import FiltroTreze101
import Lean.Data.Json

/-! Read one search tree per line. Mathematical validity of each entry and
the coverage test are defined in CoberturaExecutavel101.lean. -/
open Lean Erdos142Streaming Erdos142Packed Erdos142ParallelColors Erdos142QuarterForest

private structure Parsed where
  cases : Cases
  rows : Nat
  mode : Nat
  whole : Nat
  square : Nat
  planes : Array Nat

private def hex (s : String) : Except String Nat := do
  if s.isEmpty || s.length > 26 then throw "invalid field mask length"
  let mut n := 0
  for c in s.toList do
    let digit ← if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else throw "invalid hexadecimal digit"
    n := 16*n + digit
  if 2^101 ≤ n then throw "mask exceeds the field"
  return n

private def joinParsed (x : Nat) (a b : Parsed) : Parsed :=
  let put := fun (l h : Nat) => l ||| (h <<< (128*a.rows))
  ⟨.fork 0 x a.cases b.cases,a.rows+b.rows,put a.mode b.mode,put a.whole b.whole,
    put a.square b.square,Array.zipWith put a.planes b.planes⟩

private partial def parseTree (j : Json) : Except String Parsed := do
  let a ← j.getArr?
  match (a[0]? : Option Json) with
  | some (Json.str mode) =>
    if a.size != 8 || (mode != "G" && mode != "Q") then throw "invalid leaf"
    let possible ← hex (← a[1]!.getStr?)
    let mut planes := #[]
    for v in a.extract 2 a.size do planes := planes.push (← hex (← v.getStr?))
    let full := mode == "G"
    return ⟨.stop,1,if full then 2^101-1 else 0,if full then possible else 0,
      if full then 0 else possible,planes⟩
  | some node =>
    if a.size != 3 then throw "branch requires two children"
    let x ← node.getNat?
    if x ≥ 101 then throw "branch site outside the field"
    return joinParsed x (← parseTree a[1]!) (← parseTree a[2]!)
  | none => throw "empty tree node"

private def parseEntry (line : String) : Except String (Nat × Nat × Entry) := do
  let j ← Json.parse line
  let a ← j.getArr?
  if a.size != 2 then throw "expected a starting word and its binary tree"
  let w ← a[0]!.getNat?
  if w ≥ 2^25 then throw "invalid quartic word"
  let t ← parseTree a[1]!
  let planes := (t.planes.toList.reverse.dropWhile (· == 0)).reverse
  return (w,t.rows,⟨.root w t.cases,t.mode,⟨t.whole,planes⟩,⟨t.square,planes⟩⟩)

private def process (m k : Nat) (file : System.FilePath) (fast := true) : IO (Ledger m k) :=
  IO.FS.withFile file .read fun stream => do
    let mut acc := empty m k
    let mut roots := 0
    let mut leaves := 0
    let mut parseMs := 0
    let start ← IO.monoMsNow
    repeat
      let line ← stream.getLine
      if line.isEmpty then break
      let before ← IO.monoMsNow
      let (w,count,e) ← IO.ofExcept (parseEntry line)
      parseMs := parseMs + ((← IO.monoMsNow)-before)
      let index := w / 2^18
      if hp : index < 128 then
        let p : Fin 128 := ⟨index,hp⟩
        if acc.masks[index].testBit (w % 2^18) then throw (IO.userError s!"duplicate word {w}")
        let result := if fast then checksFast e m k else checks e m k
        if valid : result = true then
          have h : checks e m k = true := by simpa [result,checksFast_eq] using valid
          acc := record acc p (guardOf e m k index h)
        else throw (IO.userError s!"certificate rejected for word {w}")
      else throw (IO.userError "page outside the catalogue")
      roots := roots+1
      leaves := leaves+count
      if roots%100 == 0 then
        IO.println s!"{file.fileName.getD ""}: checked {roots} roots, {leaves} leaves in {(← IO.monoMsNow)-start} ms"
        (← IO.getStdout).flush
    if roots == 0 then throw (IO.userError "empty input")
    IO.println s!"{file.fileName.getD ""}: accepted {roots} roots, {leaves} leaves in {(← IO.monoMsNow)-start} ms, including {parseMs} ms parsing"
    return acc

private def processMany (m k : Nat) (files : List String) : IO (Ledger m k) := do
  if files.isEmpty || files.length > 8 then throw (IO.userError "expected one to eight input streams")
  let jobs ← files.mapM fun f => IO.asTask (process m k f) .dedicated
  let mut acc := empty m k
  for job in jobs do
    let part ← IO.ofExcept job.get
    unless (List.finRange 128).all (fun p => acc.masks[p.val] &&& part.masks[p.val] == 0) do
      throw (IO.userError "two streams covered the same word")
    acc := combine acc part
  return acc

def main (args : List String) : IO Unit := do
  match args with
  | "full" :: files =>
    let acc ← processMany 31 18 files
    unless complete32 acc do throw (IO.userError "incomplete normalized catalogue")
    IO.println "all normalized 32-point starting words covered"
  | "quartic" :: files =>
    let acc ← processMany 31 0 files
    unless covers acc Erdos142DenseThirteen.required do throw (IO.userError "incomplete quartic catalogue")
    IO.println "all normalized words with at least thirteen fourth powers covered"
  | ["partial",m,k,file] =>
    let some m := m.toNat? | throw (IO.userError "invalid global cap")
    let some k := k.toNat? | throw (IO.userError "invalid square cap")
    let _ ← process m k file
  | ["reference",m,k,file] =>
    let some m := m.toNat? | throw (IO.userError "invalid global cap")
    let some k := k.toNat? | throw (IO.userError "invalid square cap")
    let _ ← process m k file false
  | "pages" :: file :: pages =>
    if pages.isEmpty then throw (IO.userError "expected at least one page")
    let acc ← process 31 18 file
    for s in pages do
      let some n := s.toNat? | throw (IO.userError "invalid page")
      if hn : n < 128 then
        let mask := Erdos142QuarterAtlas.bitmap10 n
        unless mask &&& acc.masks[n] == mask do throw (IO.userError s!"incomplete page {n}")
        IO.println s!"complete normalized 32-point page {n}"
      else throw (IO.userError "invalid page")
  | _ => throw (IO.userError "use full FILE..., quartic FILE..., pages FILE PAGE..., or partial GLOBAL_CAP SQUARE_CAP FILE")
