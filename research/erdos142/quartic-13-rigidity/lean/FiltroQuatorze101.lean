import TodasAsPalavrasMinimas

/-! Select the heavy intersections directly from the verified catalogue
of rotation-minimal quartic intersections. -/
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142BitSliced Erdos142ParallelSets
open Erdos142Reduction
set_option maxHeartbeats 2500000

def heavyColumn (p : ℕ) :=
  let col := mixedCol 18 7 p
  let ws := addPlanes (tally.planes col) (maskWeight [false,true] (allWord 18)) 0
  ws.getD 4 0

def retained (p : ℕ) :=
  if bitmap12 p=0 then 0 else bitmap12 p &&& heavyColumn p

theorem lookup {A : Finset K} (safe : Free A) (many : 14≤(quarter∩A).card)
    (minimal : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (retained (quarterWord A/2^18)).testBit (quarterWord A%2^18)=true := by
  have base:=inTab12 A safe (by omega) minimal
  let p:=quarterWord A/2^18
  let j:=quarterWord A%2^18
  have top:=(actual_row (k:=18) (b:=7) (by decide) [false,true] (by decide) A safe
    (by change 16≤(quarter∩A).card+2;omega) minimal)
  change (((heavyColumn p &&& _) &&& _).testBit j)=true at top
  rw [Nat.testBit_and,Nat.testBit_and] at top
  have hit:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp top).1).1
  change (bitmap12 p).testBit j=true at base
  have nz : bitmap12 p≠0:=by intro h;simp [h] at base
  change (retained p).testBit j=true
  simp only [retained,if_neg nz,Nat.testBit_and,base,hit,Bool.true_and]

def includes (rows : ℕ → List ℕ) (p : ℕ) :=
  retained p &&& listed 18 p (rows p) = retained p

instance (rows : ℕ → List ℕ) (p : ℕ) : Decidable (includes rows p) := by
  unfold includes; infer_instance

theorem inList (rows : ℕ → List ℕ) (covered : ∀p : Fin 128,includes rows p.val)
    (A : Finset K) (safe : Free A) (many : 14≤(quarter∩A).card)
    (minimal : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    quarterWord A∈rows (quarterWord A/2^18) := by
  let w:=quarterWord A
  let p:=w/2^18
  let j:=w%2^18
  have small:=word_bounded A
  have hp : p<128:=by dsimp [p,w];omega
  have hit:=lookup safe many minimal
  change (retained p).testBit j=true at hit
  have eq:=congrArg (fun z : ℕ => z.testBit j) (covered ⟨p,hp⟩)
  change (retained p &&& listed 18 p (rows p)).testBit j=(retained p).testBit j at eq
  simp only [Nat.testBit_and,hit,Bool.true_and] at eq
  obtain ⟨v,hv,hdiv,hmod⟩:=locate eq
  have same : v=w := by
    have one:=Nat.mod_add_div v (2^18)
    have two:=Nat.mod_add_div w (2^18)
    change v/2^18=w/2^18 at hdiv
    change v%2^18=w%2^18 at hmod
    rw [hdiv,hmod] at one
    omega
  simpa only [same] using hv

#print axioms inList
end Erdos142PackedCatalog
