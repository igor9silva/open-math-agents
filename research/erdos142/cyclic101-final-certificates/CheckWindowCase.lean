import CapacidadePorCNFDeJanela
import Lean.Data.Json
import Std.Tactic.BVDecide.LRAT.Parser

/-! Read one mathematical window certificate. Both the semantic check and the
LRAT checker consume the very same parsed array of clauses. A certificate
with previous capacities or split assumptions has exactly those hypotheses. -/
open Lean Std.Sat Std.Tactic.BVDecide Erdos142DifferenceClauses Erdos142WindowClauses

private def dimacs (input : String) : Except String (Nat × CNF Nat) := do
  let rows := (input.splitOn "\n").map (·.trimAscii.toString)
    |>.filter fun s => !s.isEmpty && !s.startsWith "c"
  let header :: lines := rows | throw "missing DIMACS header"
  let ["p","cnf",vs,cs] := (header.splitOn " ").filter (!·.isEmpty) | throw "invalid DIMACS header"
  let some numVars := vs.toNat? | throw "invalid variable count"
  let some count := cs.toNat? | throw "invalid clause count"
  if lines.length != count then throw "incorrect clause count"
  let mut clauses := #[]
  for line in lines do
    let "0" :: rev := ((line.splitOn " ").filter (!·.isEmpty)).reverse | throw "unterminated clause"
    let mut clause := []
    for field in rev do
      let some lit := field.toInt? | throw "invalid literal"
      if lit=0 || lit.natAbs>numVars then throw "literal outside DIMACS range"
      clause := (lit.natAbs-1,decide (lit>0)) :: clause
    clauses := clauses.push clause
  return (numVars,⟨clauses⟩)

private def edge (j : Json) : Except String Edge := do
  let [u,v,c] := (←j.getArr?).toList | throw "expected an edge triple"
  return ⟨←u.getNat?,←v.getNat?,←c.getInt?⟩

private def literal (j : Json) : Except String (Nat × Bool) := do
  let [i,b] := (←j.getArr?).toList | throw "expected a split literal"
  return (←i.getNat?,←b.getBool?)

private def model (j : Json) : Except String (Finset Nat) := do
  let xs ← (←j.getArr?).mapM Json.getNat?
  return xs.toList.toFinset

private def reason (models : Array (Finset Nat)) (j : Json) : Except String Reason := do
  let tag :: args := (←j.getArr?).toList | throw "missing clause reason"
  match ←tag.getNat?, args with
  | 0,[start,steps] => return .arithmetic (←start.getNat?) (←(←steps.getArr?).mapM edge).toList
  | 1,[a,d] => return .ap (←a.getNat?) (←d.getNat?)
  | 2,[i] =>
    let some D := models[←i.getNat?]? | throw "unknown excluded model"
    return .block D
  | 3,[i,b] => return .given (←i.getNat?,←b.getBool?)
  | _,_ => throw "invalid clause reason"

private def arrayField (j : Json) (name : String) : Except String (Array Json) := do
  (←j.getObjVal? name).getArr?

private def checkInput (j : Json) (numVars : Nat) (f : CNF Nat)
    (trace : Array LRAT.IntAction) : Except String String := do
  let m ← (←j.getObjVal? "modulus").getNat?
  let w ← (←j.getObjVal? "width").getNat?
  let k ← (←j.getObjVal? "target").getNat?
  let caps ← (←arrayField j "capacities").mapM Json.getNat?
  let aux ← (←arrayField j "auxiliary").mapM edge
  let excluded ← (←arrayField j "excluded").mapM model
  let cube ← (←arrayField j "cube").mapM literal
  let why ← (←arrayField j "reasons").mapM (reason excluded)
  let cap := fun i : Nat => caps[i]?.getD 0
  unless 0<w && w≤m && caps.size=w && cap 0=0 && cap (w-1)+1=k do
    throw "invalid width, target or prefix capacity list"
  unless w+aux.size=numVars do throw "unexpected number of numVars"
  unless formulaCheck m w k cap aux excluded.toList cube.toList f why do
    throw "a clause lacks a valid mathematical explanation"
  unless LRAT.check trace f do throw "invalid LRAT refutation for the explained formula"
  return s!"Verified modulus {m}, width {w}, target {k}, {f.clauses.size} explained clauses, {trace.size} LRAT actions, {cube.size} split assumptions and {excluded.size} excluded sets."

def main (args : List String) : IO Unit := do
  let [dataPath,cnfPath,lratPath] := args | throw (IO.userError "expected explanations, CNF and LRAT")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile dataPath))
  let (numVars,f) ← IO.ofExcept (dimacs (← IO.FS.readFile cnfPath))
  let trace ← IO.ofExcept (LRAT.parseLRATProof (← IO.FS.readBinFile lratPath))
  IO.println (← IO.ofExcept (checkInput j numVars f trace))
