import SmallCover

namespace ParallelTriples.Patterns.SmallWidth
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def mask (s d x : ℕ) : ℕ := 2^x ||| 2^(x+s) ||| 2^(x+2*s) |||
  2^(x+d) ||| 2^(x+d+s) ||| 2^(x+d+2*s)

def bad (m : ℕ) : Bool := (List.range 14).any fun k =>
  let h:=k+1
  m &&& (m >>> h) &&& (m >>> (2*h)) &&& (m >>> (3*h)) != 0

def options (d : ℕ) : List ℕ := (([1,2,3,4] : List ℕ).flatMap fun s =>
  (List.range (42-(d+2*s))).map fun x => mask s d x).filter fun m => !bad m

def blocked : List (List ℕ) → ℕ → Bool
  | [],_ => false
  | opts::rest,m => opts.all fun t => bad (m|||t) || blocked rest (m|||t)

def groups := [options 3,options 2,options 4,options 1]

theorem exhausted : blocked groups 0 = true := by decide +kernel
#print axioms exhausted
end ParallelTriples.Patterns.SmallWidth
