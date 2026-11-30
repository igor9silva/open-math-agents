import LivroDosPeriodosMenores101

/-! A short ordinary-kernel replay can be supplied with numerical
obstruction hints. Every chosen obstruction is rechecked by the proved
deletion checker. The complete prefix of impossible periods is discharged
by the number of available sites at one threshold. -/
namespace Erdos142AdvisedCuts
open Finset Erdos142CyclicWords Erdos142CutCertificate Erdos142CutPages
open Erdos142Periodic Erdos142Transfer
open Erdos142SharedDigits (word ordinary)

structure Hint where
  mask : ℕ
  site : ℕ
  step : ℕ

def pick (hints : List Hint) (w : ℕ) : Option Reason :=
  (hints.find? (fun h => (w &&& h.mask)==h.mask)).map
    (fun h=>if h.step=0 then .outside h.site else .run h.site h.step)

structure Advice where
  threshold : ℕ
  hints : Array (List Hint)

def accepts (w : ℕ) (c : Advice) : Bool :=
  decide ((digits 101 w ∩ range c.threshold).card<28) &&
  (List.range (100-c.threshold)).all (fun offset =>
    let m:=c.threshold+1+offset
    check m (exceptions m) (pick (c.hints[offset]?.getD [])) 3 w)

private theorem ordinary_digits : ∀j : Fin 4,digits 101 (word j)=ordinary j := by decide +kernel

theorem exact_of_accepts (w : ℕ) (c : Advice) (m : ℕ) (S : Finset ℕ)
    (ok : accepts w c=true) (cap : (digits 101 w).card≤31) (sub : S⊆digits 101 w)
    (short : m<101) (fits : S⊆range m) (anchor : 0∈S) (large : 28≤S.card)
    (free : CyclicFree 4 m (Lift (S : Set ℕ))) : m=99 ∧ ∃j : Fin 4,S=ordinary j := by
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨low,all⟩:=ok
  have small : (digits 101 w ∩ range c.threshold).card<28 := of_decide_eq_true low
  by_cases below : m≤c.threshold
  · have contained : S⊆digits 101 w ∩ range c.threshold :=
      subset_inter sub (fits.trans (range_mono below))
    have := card_le_card contained
    omega
  · let t:=m-(c.threshold+1)
    have ht : t<100-c.threshold := by dsimp [t];omega
    have test:=List.all_eq_true.mp all t (List.mem_range.mpr ht)
    change check (c.threshold+1+t) _ _ 3 w=true at test
    rw [show c.threshold+1+t=m by dsimp [t];omega] at test
    obtain ⟨v,hv,hS⟩:=sound m _ _ 3 w S sub anchor fits (good_of_cyclic free) (by omega) test
    by_cases same : m=99
    · simp only [exceptions,same,if_pos,List.mem_ofFn] at hv
      obtain ⟨j,rfl⟩:=hv
      exact ⟨same,j,hS.trans (ordinary_digits j)⟩
    · simp [exceptions,same] at hv

#print axioms exact_of_accepts
end Erdos142AdvisedCuts
