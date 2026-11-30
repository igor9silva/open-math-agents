import Mathlib

/-! Weakly decreasing choices of offsets are sorted multisets. -/
namespace Erdos142ChainRepair

abbrev Down (n t : ℕ) := { f : Fin n → Fin t // Antitone f }

def asMultiset {n t : ℕ} (f : Down n t) : Sym (Fin t) n :=
  ⟨(List.ofFn f.val : Multiset (Fin t)),by simp⟩

private theorem sorted_offsets {n t : ℕ} (f : Down n t) :
    (List.ofFn f.val).Pairwise (·≥·) := List.pairwise_ofFn.mpr (fun _ _ h => f.property h.le)

theorem multiset_bijective (n t : ℕ) : Function.Bijective (asMultiset (n:=n) (t:=t)) := by
  constructor
  · intro f g eq
    have same := congrArg (fun s : Sym (Fin t) n => s.val.sort (·≥·)) eq
    change ((List.ofFn f.val:Multiset (Fin t)).sort (·≥·))=
      ((List.ofFn g.val:Multiset (Fin t)).sort (·≥·)) at same
    rw [Multiset.coe_sort,Multiset.coe_sort,List.mergeSort_eq_self _ (sorted_offsets f),
      List.mergeSort_eq_self _ (sorted_offsets g)] at same
    exact Subtype.ext (List.ofFn_injective same)
  · intro s
    let l := s.val.sort (·≥·)
    have len : l.length=n := (Multiset.length_sort (·≥·)).trans s.property
    let f (i : Fin n) := l[i.val]'(by rw [len];exact i.isLt)
    have back : List.ofFn f=l := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using len.symm
      · intro i hi hj
        rw [List.getElem_ofFn]
    have order : (List.ofFn f).Pairwise (·≥·) := by rw [back];exact Multiset.pairwise_sort _ _
    have mono : Antitone f := by
      intro i j le
      rcases le.lt_or_eq with lt|rfl
      · exact List.pairwise_ofFn.mp order lt
      · rfl
    refine ⟨⟨f,mono⟩,Subtype.ext ?_⟩
    change (List.ofFn f:Multiset (Fin t))=s.val
    rw [back]
    exact Multiset.sort_eq _ _

theorem count_down (n t : ℕ) : Nat.card (Down n t)=(t+n-1).choose n := by
  rw [Nat.card_congr (Equiv.ofBijective _ (multiset_bijective n t)),Sym.natCard_sym_eq_choose]
  simp

#print axioms count_down
end Erdos142ChainRepair
