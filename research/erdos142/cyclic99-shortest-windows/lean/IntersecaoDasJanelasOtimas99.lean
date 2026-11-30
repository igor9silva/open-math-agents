import DoisIntervalosCurtos99

/-! Affine overlap of the specified 28- and 29-point witnesses of widths 58
and 62. The statement concerns these explicit sets without assuming their
enumerative optimality. -/
namespace Erdos142NarrowOverlap99
open Finset Erdos142CyclicWords
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def firstPoints : List ℕ :=
  [0,1,2,4,8,9,10,17,21,22,23,26,27,28,30,31,33,37,40,41,42,46,48,52,53,54,56,57]
def leftWord : ℕ := 248057669542348567
def rightWord : ℕ := 2686180583480578413
def opt : List (ℕ×ℕ) := [(1,2),(59,3),(59,45),(86,54)]
def count (u v : ℕ) := firstPoints.countP (fun x=>rightWord.testBit ((u*x+v)%99))
def retained (u v : ℕ) :=
  (digits 58 leftWord).filter (fun x=>(u*x+v)%99 ∈ digits 62 rightWord)

private theorem lists : firstPoints.Nodup ∧ firstPoints.toFinset=digits 58 leftWord := by decide +kernel
private theorem reads : ∀j : Fin 99,rightWord.testBit j.val=true ↔ j.val∈digits 62 rightWord := by decide +kernel

theorem count_exact (u v : ℕ) : count u v=(retained u v).card := by
  have eq : retained u v=(firstPoints.filter (fun x=>rightWord.testBit ((u*x+v)%99))).toFinset := by
    ext x
    rw [retained,←lists.2]
    simp only [mem_filter,List.mem_toFinset,List.mem_filter]
    apply and_congr_right
    intro _
    exact (reads ⟨_,Nat.mod_lt _ (by decide)⟩).symm
  rw [eq,List.toFinset_card_of_nodup (lists.1.filter _),count,List.countP_eq_length_filter]

private def goodRow (u : ℕ) : Bool :=
  if Nat.Coprime u 99 then (List.range 99).all (fun v=>
    let c:=count u v
    decide (c≤16 ∧ (c=16 ↔ (u,v)∈opt))) else true

private theorem checked : ∀u : Fin 99,goodRow u.val=true := by decide +kernel

theorem affine_maximum (u v : Fin 99) (unit : Nat.Coprime u.val 99) :
    (retained u.val v.val).card≤16 ∧
      ((retained u.val v.val).card=16 ↔ (u.val,v.val)∈opt) := by
  have row:=checked u
  unfold goodRow at row
  rw [if_pos unit] at row
  have result:=of_decide_eq_true (List.all_eq_true.mp row v.val (List.mem_range.mpr v.isLt))
  simpa only [count_exact] using result

#print axioms count_exact
#print axioms affine_maximum
end Erdos142NarrowOverlap99
