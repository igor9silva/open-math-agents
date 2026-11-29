import FronteirasDePrefixos

namespace Erdos142MissingSites
open Finset Erdos142Seven
set_option maxHeartbeats 1500000

def selected (n m : ℕ) : Finset ℕ := (Icc 1 n).filter (fun x => m.testBit x)
def valid (k n : ℕ) (e : ℕ×ℕ) := 1≤e.1 ∧ 0<e.2 ∧ e.1+(k-1)*e.2≤n
instance (k n : ℕ) (e : ℕ×ℕ) : Decidable (valid k n e) := by unfold valid; infer_instance
def sites (e : ℕ×ℕ) (i : ℕ) := e.1+i*e.2
def hits (k n : ℕ) (B : Finset ℕ) := ∀ e, valid k n e → ∃ i<k,sites e i∈B
def needs (k n t m : ℕ) := ∀ B : Finset ℕ,hits k n B → selected n m⊆B → t≤B.card

theorem pack {k n t m : ℕ} (es : Finset (ℕ×ℕ)) (good : ∀ e∈es,valid k n e)
    (away : ∀ e∈es,∀ i∈range k,sites e i∉selected n m)
    (sep : ∀ e∈es,∀ f∈es,e≠f → ∀ i∈range k,∀ j∈range k,sites e i≠sites f j)
    (large : t≤(selected n m).card+es.card) : needs k n t m := by
  classical
  intro B meets inc
  have pick (e : {e // e∈es}) : ∃ i<k,sites e.val i∈B := meets _ (good _ e.property)
  choose idx short mem using pick
  let target := B \ selected n m
  let first (e : {e // e∈es}) : {x // x∈target} :=
    ⟨sites e.val (idx e),mem_sdiff.mpr ⟨mem e,away _ e.property _ (mem_range.mpr (short e))⟩⟩
  have injective : Function.Injective first := by
    intro e f eq
    by_contra ne
    apply sep _ e.property _ f.property (fun h => ne (Subtype.ext h)) _ (mem_range.mpr (short e)) _ (mem_range.mpr (short f))
    exact congrArg Subtype.val eq
  have slots : es.card ≤ target.card := by simpa using Fintype.card_le_of_injective first injective
  have total := card_sdiff_add_card_eq_card inc
  change es.card ≤ (B \ selected n m).card at slots
  omega

theorem divide {k n t m : ℕ} (e : ℕ×ℕ) (good : valid k n e)
    (each : ∀ i : Fin k,needs k n t (m ||| 2^(sites e i.val))) : needs k n t m := by
  intro B meets sub
  obtain ⟨i,hi,hit⟩ := meets _ good
  apply each ⟨i,hi⟩ B meets
  intro x hx
  obtain ⟨loc,bit⟩ := mem_filter.mp hx
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
  rcases bit with old|rfl
  · exact sub (mem_filter.mpr ⟨loc,old⟩)
  · exact hit

theorem upper {k n t : ℕ} (hk : 1<k) (proof : needs k n t 0) : r k n ≤ n-t := by
  classical
  obtain ⟨S,loc,free,size⟩ := ProgressionProduct.extremizer (k:=k) hk n
  let B := Icc 1 n \ S
  have meet : hits k n B := by
    rintro ⟨a,d⟩ ⟨lo,hd,hi⟩
    by_contra! missed
    apply (free_iff hk _).mp free a d hd
    intro i small
    have le := Nat.mul_le_mul_right d (show i≤k-1 by omega)
    have inside : a+i*d∈Icc 1 n := mem_Icc.mpr ⟨by change 1≤a at lo; omega,by change a+(k-1)*d≤n at hi; omega⟩
    by_contra! outside
    exact missed i small (mem_sdiff.mpr ⟨inside,outside⟩)
  have need := proof B meet (by simp [selected])
  have total : B.card+S.card=n := by simpa [B] using (card_sdiff_add_card_eq_card loc)
  change S.card=r k n at size
  rw [←size]
  omega

#print axioms upper
end Erdos142MissingSites
