import ClassificacaoApenasNosMaximos101
import Larguras101

/-! The exact upper tail of the cyclic window profile, conditional on the
finite catalogue's completeness. The lower witnesses are unconditional. -/
namespace Erdos142CompleteWindows
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits Erdos142AffineNormal
open Erdos142Widths
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

def Fits (A : Finset G) (w : ℕ) := ∀x∈A,x.val<w
def Attains (w k : ℕ) : Prop :=
  (∀A : Finset G, Free A → Fits A w → A.card≤k) ∧
  ∃ A : Finset G, Free A ∧ Fits A w ∧ A.card=k

def shortSet : Finset G :=
  univ.filter (fun x : G => (53217770601109853927 : ℕ).testBit x.val=true)

theorem thirty_witness : Free shortSet ∧ Fits shortSet 66 ∧ shortSet.card=30 := by
  constructor
  · simp only [Free,shortSet,mem_filter,mem_univ,true_and]
    decide +kernel
  · unfold Fits
    decide +kernel

private theorem width_at_least (i : Fin 16) : 76≤width i := by revert i; decide +kernel

theorem member_needs_76 {A : Finset G} {w : ℕ} (known : A∈family univ) (fit : Fits A w) :
    76≤w := by
  obtain ⟨i,_,u,v,nu,e⟩:=mem_family.mp known
  refine (width_at_least i).trans ((sharp_width i).2 u v nu w ?_)
  intro x hx
  rw [e] at hx
  exact fit x hx

theorem upper_tail (classified : NormalClassification) {w : ℕ} (wide : 66≤w) :
    Attains w (if w<76 then 30 else 31) := by
  by_cases narrow : w<76
  · rw [if_pos narrow]
    constructor
    · intro A safe fit
      by_contra! h
      have known := (large_sets_of_normal_classification classified safe (by omega : 31≤A.card)).2
      exact (Nat.not_le_of_lt narrow) (member_needs_76 known fit)
    · obtain ⟨safe,fit,size⟩:=thirty_witness
      exact ⟨shortSet,safe,fun x hx=>(fit x hx).trans_le wide,size⟩
  · rw [if_neg narrow]
    constructor
    · intro A safe _
      by_cases large : 31≤A.card
      · exact (large_sets_of_normal_classification classified safe large).1.le
      · omega
    · refine ⟨representative 0,free 0,?_,size 0⟩
      intro x hx
      have room:=(sharp_width 0).1 x hx
      have z : width 0=76 := by decide +kernel
      omega

#print axioms thirty_witness
#print axioms member_needs_76
#print axioms upper_tail
end Erdos142CompleteWindows
