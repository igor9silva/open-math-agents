import LivroDosPeriodosMenores101

open Erdos142CutCertificate Erdos142CutPages

def main (args : List String) : IO UInt32 := do
  let w := cut (parent 11) 1 1
  if !(check 99 (exceptions 99) (choose 99) 3 w) then
    IO.eprintln "The known positive placement was rejected."
    return 1
  if check 99 [] (choose 99) 3 w then
    IO.eprintln "Deleting the required model should reject this placement."
    return 1
  if check 99 [] (fun _ => some (.run 0 0)) 3 w then
    IO.eprintln "A zero-step obstruction should be rejected."
    return 1
  if check 101 [] (choose 101) 3 w then
    IO.eprintln "The original free parent must not be excluded."
    return 1
  IO.println "Four controls passed (positive placement, missing model, zero step, original period)."
  if args == ["sample"] then return 0
  if args != ["all"] then
    IO.eprintln "Expected sample or all."
    return 2
  let mut pages := 0
  let mut roots := 0
  for i in List.finRange 16 do
    for j in List.range 100 do
      let u := j+1
      if !(page i u) then
        IO.eprintln s!"Rejected parent {i.val}, scale {u}."
        return 1
      pages := pages+1
      roots := roots+(active (parent i)).length*73
    IO.println s!"Accepted parent {i.val}, cumulative {pages} pages and {roots} cut/period checks."
    (← IO.getStdout).flush
  if pages != 1600 || roots != 3620800 then
    IO.eprintln "Incomplete parent, scale, origin or period coverage."
    return 1
  return 0
