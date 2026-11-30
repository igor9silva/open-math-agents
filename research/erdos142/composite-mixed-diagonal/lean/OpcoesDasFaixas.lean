import ArvoreDeProgressoes
import ResiduosDoTraco
import Mathlib.Data.List.Sublists

/-! Computable domains for a contiguous singleton run, an exceptional
row, and the final partial row. Collected masks use positive site indices. -/
namespace Erdos142DomainProof
open Erdos142PrimeRigidity
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

def pairOK (p n k delta : ℕ) : Bool :=
  decide (k ∣ delta) && (List.range (n-k)).all (fun i => (k*p-delta)%(k+i+1) != 0)

def appendOK (p n cap c : ℕ) (prev : List ℕ) : Bool :=
  (List.range prev.length).all (fun i => pairOK p n (i+1) (prev[i]!-c)) &&
  (decide (prev.length < cap) || !(List.range cap).all (fun i => prev[i]! == c))

def traceOptions (p n cap : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0,prev => [prev.reverse]
  | fuel+1,prev => (List.range (prev.headD p)).flatMap fun j =>
    if appendOK p n cap (j+1) prev then traceOptions p n cap fuel ((j+1)::prev) else []

def traceSites (p u : ℕ) (cols : List ℕ) :=
  (List.range cols.length).map (fun i => (u+i)*p+cols[i]!)

def singleDomain (p cap u n : ℕ) : Domain := (traceOptions p n cap n []).map
  (fun cols => siteMask (traceSites p u cols))

def rowList (p u w : ℕ) := (List.range w).map (fun i => u*p+1+i)

def severalDomain (p u w k : ℕ) : Domain := ((rowList p u w).sublistsLen k).map siteMask

/-- Two surplus units are assigned to row indices a and b. Index p−1
is the partial row. The four cases include repeated indices and empty runs. -/
def rowFamily (p cap a b : ℕ) : Family :=
  let R := p-1
  let run := singleDomain p cap
  let row := fun i k => severalDomain p i p k
  let tail := fun k => severalDomain p R 3 k
  if a=R then [run 0 R,tail 2]
  else if a=b then [run 0 a,row a 3,run (a+1) (R-(a+1)),tail 0]
  else if b=R then [run 0 a,row a 2,run (a+1) (R-(a+1)),tail 1]
  else [run 0 a,row a 2,run (a+1) (b-(a+1)),row b 2,run (b+1) (R-(b+1)),tail 0]

end Erdos142DomainProof
