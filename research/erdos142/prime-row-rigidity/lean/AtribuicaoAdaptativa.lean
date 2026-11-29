import RepresentantesAdaptativos
import AtribuicaoDosPassos

/-! Two-pass assignment for a general grouping with stretch Q. The labels
may exceed p and distinct labels may have the same residue. -/
namespace Erdos142Adaptive
open Finset Erdos142ColumnMatching Erdos142PartialMatching
set_option maxHeartbeats 2200000

theorem assign {p Q h j E : ℕ} {g : ℕ → ℕ} (prime : p.Prime) (grp : Grouping p Q g)
    (jp : j < p) (hp : h < p) (size : 2*(2+(labels p g).card+E*Q) < j)
    (mix : Q*p^3 < (E+1)*(j/2)*h^2) :
    ∃ S : Finset ℕ,∃ f t : ℕ → ℕ,S ⊆ labels p g ∧ Set.InjOn f (S:Set ℕ) ∧
      (∀ s∈S,f s∈Icc 3 j ∧ shared p 1 h s (f s)) ∧ Set.InjOn t (unassigned p g S:Set ℕ) ∧
      ∀ d∈unassigned p g S,t d∈Icc 3 j \ S.image f ∧ single p j d (t d) := by
  classical
  let U := labels p g
  let B := Icc 3 j
  obtain ⟨S,f,sub,inj,inside,none⟩ := partial_assignment U B (shared p 1 h)
  let V := U \ S
  let C := B \ S.image f
  have interval : B.card=j-2 := by simp [B,Nat.card_Icc]
  have used : (S.image f).card ≤ U.card := card_image_le.trans (card_le_card sub)
  have cost := le_card_sdiff (S.image f) B
  change B.card-(S.image f).card ≤ C.card at cost
  change 2*(2+U.card+E*Q)<j at size
  have half : j/2 ≤ C.card := by omega
  have incidence := lifted_incidence prime hp V C (Q:=Q) (by
    intro s hs;have mem := (mem_sdiff.mp hs).1
    obtain ⟨d,hd,rfl⟩ := mem_image.mp mem
    exact ⟨grp.unit d hd,label_bound prime grp mem⟩) (by
    intro b hb;exact (mem_Icc.mp (mem_sdiff.mp hb).1).2.trans_lt jp) none
  have exc : V.card ≤ E := by
    by_contra! large
    have both := Nat.mul_le_mul (show E+1 ≤ V.card by omega) half
    have total := Nat.mul_le_mul_right (h^2) both
    omega
  let T := unassigned p g S
  have residual := missed_le grp S
  change T.card ≤ V.card*Q at residual
  have few : T.card ≤ E*Q := residual.trans (Nat.mul_le_mul_right Q exc)
  obtain ⟨T',t,sub',inj',placed,rest⟩ := partial_assignment T C (single p j)
  have full : T'=T := by
    apply Subset.antisymm sub'
    intro d hd
    by_contra unused
    have dom := mem_Icc.mp (mem_filter.mp hd).1
    let free := C \ T'.image t
    have avoid := empty_single prime jp (d:=d) (by omega) (by omega) free (by
      intro b hb;have bounds := mem_Icc.mp (mem_sdiff.mp (mem_sdiff.mp hb).1).1
      exact ⟨by omega,by omega⟩) (rest d (mem_sdiff.mpr ⟨hd,unused⟩))
    have cols := le_card_sdiff (T'.image t) C
    change C.card-(T'.image t).card ≤ free.card at cols
    have spent : (T'.image t).card ≤ E*Q := card_image_le.trans ((card_le_card sub').trans few)
    have cut := Nat.div_le_div_left (a:=j) dom.1 (by decide)
    omega
  subst T'
  exact ⟨S,f,t,sub,inj,inside,inj',placed⟩

#print axioms assign
end Erdos142Adaptive
