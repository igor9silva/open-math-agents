import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide.LRAT

/-- Read the one-clause-per-line DIMACS format used by the interval encoder. -/
def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let input ← IO.FS.readFile path
  let mut clauses := #[]
  let mut expected := none
  for row in input.splitOn "\n" do
    let terms := (row.trimAscii.toString.splitOn " ").filter (· != "")
    match terms with
    | [] => pure ()
    | "p" :: "cnf" :: _ :: sz :: [] => expected := sz.toNat?
    | _ =>
      unless terms.getLast? == some "0" do throw <| IO.userError "Clause terminator missing"
      let mut cl := #[]
      for st in terms.dropLast do
        let some v := st.toInt? | throw <| IO.userError "Invalid literal"
        if v == 0 then throw <| IO.userError "Unexpected zero literal"
        cl := cl.push (v.natAbs-1,decide (v>0))
      clauses := clauses.push cl.toList
  unless expected == some clauses.size do throw <| IO.userError "Unexpected DIMACS clause count"
  return ⟨clauses⟩

def main (args : List String) : IO Unit := do
  let [cnfPath, proofPath] := args | throw <| IO.userError "Expected CNF and LRAT proof"
  let cnf ← readCNF cnfPath
  let proof ← loadLRATProof proofPath
  unless check proof cnf do throw <| IO.userError "Certificate rejected"
  IO.println s!"Lean's LRAT checker accepted {proof.size} actions for {cnf.clauses.size} input clauses."
