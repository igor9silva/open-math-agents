import DadosInteirosDasIncidencias
import SaldosNumericosDasIncidencias
import UnicidadeDoSaldoInteiro

/-! These computable predicates are the complete finite obligations for
the cyclic Gram bound. The analytic implications are proved separately. -/
namespace Erdos142Gram101
open Finset Erdos142Gram Erdos142SignedLedger
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def factor (j r : ℕ) := signed 32 j (factorRows.getD r 0)
def wave (i : ℕ) := signed 6 i waveData
def product (r s : ℕ) := signed 56 s (productRows.getD r 0)
def correlation (d : ℕ) := signed 16 d correlationData
def moment (q b : ℕ) := signed 64 b (momentRows.getD q 0)
def rep (i : Shape) := bitsShape (digit 28 i.val shapeData)
def baseTag (j : Fin 20) : Shape := ⟨j.val,by omega⟩
def gramMap (q b : ℕ) := digit 23 b (affineRows.getD q 0)
def extMap (j x : ℕ) := digit 23 x (extensionWitnesses.getD j 0)
def multiplier (j : ℕ) := signed 64 j multiplierData
def residual (i : Shape) := signed 64 i.val residualData

def gramRow (q : ℕ) : List (Term 437) :=
  List.ofFn (fun b : Fin 101 => (tag (gramMap q b.val),moment q b.val))
def extRow (j : Fin 20) : List (Term 437) :=
  let h := multiplier (j.val+2)
  (baseTag j, 44*h)::List.ofFn (fun x : Fin 101 => (tag (extMap j.val x.val),-h))
def tailRow : List (Term 437) :=
  (0,-multiplier 0)::(20,-multiplier 1)::List.ofFn (fun i : Shape => (i,-residual i))
def ledger : List (Term 437) :=
  (List.ofFn (fun q : Fin 101 => gramRow q.val)).flatten ++
    (List.ofFn extRow).flatten ++ tailRow

def place (i : Shape) : ℤ := ((1:ℕ) <<< (64*i.val):ℕ)
theorem place_eq (i : Shape) : place i = (2^64:ℤ)^i.val := by
  simp [place,Nat.shiftLeft_eq, pow_mul]

def correlationTest := allN 101 (fun d => decide
  (correlation d = sumN 101 (fun x => wave x * wave ((x+d)%101))))
def productTest (r : ℕ) := allN 101 (fun s => decide
  (product r s = sumN 50 (fun j => factor j r * factor j s)))
def momentTest (q : ℕ) := allN 101 (fun b => decide
  (moment q b = sumN 101 (fun r => product r ((r*q)%101) * correlation ((r*b)%101))))
def orbitTest (q : ℕ) := allN 101 (fun b =>
  witness rep (pair 1 0 ∪ pair (q:K) (b:K)) (gramMap q b))
def extTest (j : Fin 20) := allN 101 (fun x =>
  witness rep (insert (x:K) (rep (baseTag j))) (extMap j.val x))
def gramBalance (q : ℕ) := decide
  (value (gramRow q) place = gramPacked.getD q 0 ∧ mass (gramRow q) = gramMass.getD q 0)
def extBalance (j : Fin 20) := decide
  (value (extRow j) place = extPacked.getD j.val 0 ∧ mass (extRow j) = extMass.getD j.val 0)
def tailBalance := decide (value tailRow place = tailPacked ∧ mass tailRow = tailMass)
def gramPage (q : ℕ) := productTest q && momentTest q && orbitTest q && gramBalance q
def extPage (j : Fin 20) := extTest j && extBalance j

end Erdos142Gram101
