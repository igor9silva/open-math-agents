import CaminhosDeColoracoesParalelas
import Lean.Elab.Term

/-! Read certificate data as ordinary kernel literals and constructors.
The elaborators only construct terms: the statements about these terms
are checked by reduction and replayed by the Lean kernel. -/
namespace Erdos142Literal
open Lean Elab Term Erdos142ParallelColors Erdos142Reduction

private def digit (b : UInt8) : Option Nat :=
  let x := b.toNat
  if 48≤x && x≤57 then some (x-48)
  else if 97≤x && x≤102 then some (x-87)
  else none

private partial def assemble (parts : Array Nat) (start count : Nat) : Nat :=
  if count=0 then 0 else if count=1 then parts[start]!
  else
    let left := count/2
    assemble parts start left ||| (assemble parts (start+left) (count-left) <<< (64*left))

private def wordValue (s : String) : Except String Nat := do
  let bytes := s.toUTF8
  if bytes.size=0 then throw "empty word"
  let mut parts := #[]
  let mut part := 0
  for off in [:bytes.size] do
    let some d := digit bytes[bytes.size-1-off]! | throw "invalid hexadecimal word"
    part := part ||| (d <<< (4*(off%16)))
    if off%16=15 || off+1=bytes.size then
      parts := parts.push part
      part := 0
  return assemble parts 0 parts.size

elab "certWord% " t:str : term => do
  match wordValue t.getString with
  | .ok n => return mkRawNatLit n
  | .error msg => throwErrorAt t msg

def splitAt (x : Nat) (yes no : Cases) : Cases := .fork 0 (x:G) yes no

private def caseExpr (s : String) : Except String Expr := do
  let bytes := s.toUTF8
  if bytes.size = 0 || bytes.size % 2 != 0 then throw "invalid tree length"
  let mut stack := #[]
  for k in [:bytes.size/2] do
    let pos := bytes.size-2-2*k
    let some a := digit bytes[pos]! | throw "invalid tree digit"
    let some b := digit bytes[pos+1]! | throw "invalid tree digit"
    let code := 16*a+b
    if code=255 then stack := stack.push (Lean.mkConst ``Cases.stop)
    else
      if code≥101 || stack.size<2 then throw "invalid tree node"
      let yes := stack.back!
      stack := stack.pop
      let no := stack.back!
      stack := stack.pop
      stack := stack.push (mkApp3 (Lean.mkConst ``splitAt) (mkRawNatLit code) yes no)
  if stack.size != 1 then throw "tree did not consume the input"
  return stack.back!

elab "certTree% " t:str : term => do
  match caseExpr t.getString with
  | .ok e => return e
  | .error msg => throwErrorAt t msg

example : certWord% "abbcccddddeeeeffff0123456789"=0xabbcccddddeeeeffff0123456789 := rfl
example : certTree% "1102ffffff" = splitAt 17 (splitAt 2 .stop .stop) .stop := rfl
end Erdos142Literal
