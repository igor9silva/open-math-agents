import FaixaDeMultiplicadores
import RepresentantesAdaptativos

/-! The adaptive divisibility labels may be assigned in any band of
nonzero residues. The second matching leaves a prescribed margin of s
multipliers so that a hole can protect a center below the last row. -/
namespace Erdos142Adaptive
open Finset Erdos142ColumnMatching Erdos142PartialMatching Erdos142BandAssignment
set_option maxHeartbeats 2300000

theorem assign_in_band {p Q h s E : ℕ} {label : ℕ → ℕ} (prime : p.Prime) (grp : Grouping p Q label)
    (hp : h < p) (sp : s < p) (B : Finset ℕ) (fit : ∀ b∈B,0 < b ∧ b < p)
    (size : s+(labels p label).card+E*Q < B.card) (mix : Q*p^3 < (E+1)*s*h^2) :
    ∃ S : Finset ℕ,∃ f g : ℕ → ℕ,S ⊆ labels p label ∧ Set.InjOn f (S:Set ℕ) ∧
      (∀ u∈S,f u∈B ∧ shared p 1 h u (f u)) ∧ Set.InjOn g (unassigned p label S:Set ℕ) ∧
      ∀ d∈unassigned p label S,g d∈B \ S.image f ∧ shortEdge p s d (g d) := by
  classical
  let U := labels p label
  obtain ⟨S,f,sub,inj,inside,none⟩ := partial_assignment U B (shared p 1 h)
  let V := U \ S
  let C := B \ S.image f
  have used : (S.image f).card ≤ U.card := card_image_le.trans (card_le_card sub)
  have avail := le_card_sdiff (S.image f) B
  change B.card-(S.image f).card ≤ C.card at avail
  change s+U.card+E*Q < B.card at size
  have left : s ≤ C.card := by omega
  have count := lifted_incidence prime hp V C (Q:=Q) (by
    intro u hu;have member := (mem_sdiff.mp hu).1
    obtain ⟨d,hd,rfl⟩ := mem_image.mp member
    exact ⟨grp.unit d hd,label_bound prime grp member⟩)
    (fun b hb => (fit b (mem_sdiff.mp hb).1).2) none
  have exc : V.card ≤ E := by
    by_contra! large
    have cap := Nat.mul_le_mul_right (h^2) (Nat.mul_le_mul (show E+1 ≤ V.card by omega) left)
    omega
  let T := unassigned p label S
  have residual := missed_le grp S
  change T.card ≤ V.card*Q at residual
  have few := residual.trans (Nat.mul_le_mul_right Q exc)
  obtain ⟨T',g,sub',inj',ann,rest⟩ := partial_assignment T C (shortEdge p s)
  have full : T'=T := by
    apply Subset.antisymm sub'
    intro d hd
    by_contra unused
    have dom := mem_Icc.mp (mem_filter.mp hd).1
    let free := C \ T'.image g
    have avoid := empty_short prime sp (d:=d) (by omega) (by omega) free
      (fun b hb => fit b (mem_sdiff.mp (mem_sdiff.mp hb).1).1)
      (rest d (mem_sdiff.mpr ⟨hd,unused⟩))
    have cols := le_card_sdiff (T'.image g) C
    change C.card-(T'.image g).card ≤ free.card at cols
    have spent := (card_image_le (f:=g) (s:=T')).trans ((card_le_card sub').trans few)
    omega
  subst T'
  exact ⟨S,f,g,sub,inj,inside,inj',ann⟩

#print axioms assign_in_band
end Erdos142Adaptive
