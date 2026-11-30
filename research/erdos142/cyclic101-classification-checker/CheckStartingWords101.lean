import CatalogoDoNonoQuarto101
import Init.Data.ByteArray.Extra

/-! Independently compare each catalogue page with the bit-sliced Lean specification. -/
open Erdos142QuarterAtlas

private partial def unpack (b : ByteArray) (i limbs : Nat) : Nat :=
  if limbs=0 then 0 else if limbs=1 then (b.extract i (i+8)).toUInt64LE!.toNat
  else
    let lo := limbs/2
    unpack b i lo ||| (unpack b (i+8*lo) (limbs-lo) <<< (64*lo))

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected 128 little-endian catalogue pages")
  let b ← IO.FS.readBinFile path
  unless b.size=128*32768 do throw (IO.userError "wrong table size")
  for i in [:128] do
    unless required9 i=unpack b (i*32768) 4096 do throw (IO.userError s!"different page {i}")
  IO.println "All 128 pages agree exactly with Erdos142QuarterAtlas.required9."
