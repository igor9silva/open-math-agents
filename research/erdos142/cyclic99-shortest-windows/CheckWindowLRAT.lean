import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-! Replay a text LRAT refutation for a one-clause-per-line DIMACS file.
The generator-to-progression correspondence is separate from CNF soundness. -/
open Std.Sat Std.Tactic.BVDecide

private def dimacs (input : String) : Except String (CNF Nat) := do
  let rows := (input.splitOn "\n").map (·.trimAscii.toString) |>.filter fun s => !s.isEmpty && !s.startsWith "c"
  let header :: lines := rows | throw "missing header"
  let ["p","cnf",vs,cs] := (header.splitOn " ").filter (!·.isEmpty) | throw "bad header"
  let some variables := vs.toNat? | throw "bad variable count"
  let some count := cs.toNat? | throw "bad clause count"
  if lines.length != count then throw "wrong clause count"
  let mut clauses := #[]
  for line in lines do
    let nums := (line.splitOn " ").filter (!·.isEmpty)
    let "0" :: rev := nums.reverse | throw "unterminated clause"
    let mut clause := []
    for n in rev do
      let some lit := n.toInt? | throw "bad literal"
      if lit=0 || lit.natAbs>variables then throw "literal outside declared range"
      clause := (lit.natAbs-1,decide (lit>0)) :: clause
    clauses := clauses.push clause
  return ⟨clauses⟩

def main (args : List String) : IO Unit := do
  let [cnfPath,lratPath] := args | throw (IO.userError "expected a CNF and an LRAT proof")
  let formula ← IO.ofExcept (dimacs (← IO.FS.readFile cnfPath))
  let proof ← IO.ofExcept (LRAT.parseLRATProof (← IO.FS.readBinFile lratPath))
  unless LRAT.check proof formula do throw (IO.userError "LRAT proof rejected")
  IO.println s!"LRAT checker accepted {proof.size} actions for {formula.clauses.size} clauses."

#print axioms Std.Tactic.BVDecide.LRAT.check_sound
