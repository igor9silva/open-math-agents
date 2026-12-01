import LeanChecker

/-! Replay the explicitly named module using the shipped LeanChecker entry
point. The command-line checker's prefix discovery can take much longer
than checking the module in a large Mathlib checkout. -/
open Lean

unsafe def replayNamedModule : IO Unit := do
  let some target ← IO.getEnv "ERDOS142_REPLAY_MODULE"
    | throw <| IO.userError "ERDOS142_REPLAY_MODULE is required"
  let name := target.toName
  if name.isAnonymous then throw <| IO.userError "expected one explicit module name"
  initSearchPath (← findSysroot)
  replayFromImports name
  IO.println s!"replaying {name}"

#eval replayNamedModule
