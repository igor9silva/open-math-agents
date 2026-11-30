import ParesDeOrbitas3259
import Mathlib.Tactic.Ring

/-! The table can be replayed with an explicit addition chain for exponent 181. -/
namespace Erdos142OrbitPairs
open ThreeColourException
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fastTag (x:F) : F :=
  let a:=x*x; let b:=a*a; let c:=b*b; let d:=c*c
  let e:=d*d; let f:=e*e; let g:=f*f
  g*e*d*b*x

private theorem fastTag_eq (x:F) : fastTag x=x^181 := by
  unfold fastTag
  ring

private def fastSite (i j : ℕ) (z:F) (c:C) : Prop :=
  if c=0 then (fastTag z)^3=1 else if c=1 then fastTag z=label i else fastTag z=label j
private instance (i j : ℕ) (z:F) (c:C) : Decidable (fastSite i j z c) := by
  unfold fastSite
  split
  · infer_instance
  · split <;> infer_instance

private theorem fastSite_eq (i j : ℕ) (z:F) (c:C) : fastSite i j z c=Site i j z c := by
  simp only [fastSite,Site,fastTag_eq,←pow_mul,show 181*3=543 by decide]

private def fastRun (i j w : ℕ) : Prop :=
  let c:C:=((w/3259/3259:ℕ):C)
  let a:F:=((w/3259%3259:ℕ):F)
  let d:F:=((w%3259:ℕ):F)
  fastSite i j a c ∧ fastSite i j (a+d) (c+1) ∧
    fastSite i j (a+2*d) (c+2*1) ∧ fastSite i j (a+3*d) (c+3*1)
private instance (i j w : ℕ) : Decidable (fastRun i j w) := by unfold fastRun;infer_instance
private theorem fastRun_eq (i j w : ℕ) : fastRun i j w=Run i j w := by
  simp only [fastRun,Run,fastSite_eq]

private def quickPair (i j : ℕ) := decide (Good i j ∨ fastRun i j (entry i j))
private theorem quickPair_eq (i j : ℕ) : quickPair i j = decide (Good i j ∨ Run i j (entry i j)) := by
  simp only [quickPair,fastRun_eq]

theorem fast_certificate : certificate=true := by
  have checked : (List.range 18).all (fun i=>(List.range 18).all (quickPair i))=true := by decide +kernel
  have each (i : ℕ) : (List.range 18).all (quickPair i)=rowCheck i := by
    unfold rowCheck
    rw [show quickPair i=(fun j=>decide (Good i j ∨ Run i j (entry i j))) from funext (quickPair_eq i)]
  change (List.range 18).all rowCheck = true
  have functions : (fun i=>(List.range 18).all (quickPair i))=rowCheck := funext each
  rw [←functions]
  exact checked

#print axioms fast_certificate
end Erdos142OrbitPairs
