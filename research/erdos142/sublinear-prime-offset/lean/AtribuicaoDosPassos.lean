import RetanguloDeColunas
import PassosSemGrupo

namespace Erdos142StepAssignment
open Finset Erdos142PartialMatching Erdos142ColumnMatching Erdos142GroupedSteps Erdos142UnmatchedSteps
set_option maxHeartbeats 1700000

theorem two_passes {p Q j h E : ℕ} (prime : p.Prime) (Q1 : 0 < Q) (Qp : Q < p)
    (jp : j < p) (hp : h < p) (space : 2*(2+(groups p Q).card+E*Q) < j)
    (mix : p^3 < (E+1)*(j/2)*h^2) :
    ∃ S : Finset ℕ,∃ f g : ℕ → ℕ,S ⊆ groups p Q ∧ Set.InjOn f (S:Set ℕ) ∧
      (∀ u∈S,f u∈Icc 3 j ∧ shared p Q h u (f u)) ∧
      Set.InjOn g (missed p Q S:Set ℕ) ∧
      ∀ d∈missed p Q S,g d∈Icc 3 j \ S.image f ∧ single p j d (g d) := by
  classical
  let U := groups p Q
  let B := Icc 3 j
  obtain ⟨S,f,sub,inj,inside,none⟩ := partial_assignment U B (shared p Q h)
  let V := U \ S
  let C := B \ S.image f
  have dG (u : ℕ) (hu : u∈U) : 0 < u ∧ u < p := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    have t := mem_Icc.mp hd
    exact representative_small t.1 (by omega)
  have interval : B.card=j-2 := by simp [B,Nat.card_Icc]
  have used : (S.image f).card ≤ U.card := (card_image_le).trans (card_le_card sub)
  change 2*(2+U.card+E*Q) < j at space
  have cost := le_card_sdiff (S.image f) B
  change B.card-(S.image f).card ≤ C.card at cost
  have half : j/2 ≤ C.card := by omega
  have incidence := empty_shared prime Q1 Qp hp V C
    (fun u hu => dG u (mem_sdiff.mp hu).1)
    (fun b hb => ((mem_Icc.mp (mem_sdiff.mp hb).1).2).trans_lt jp) none
  have exc : V.card ≤ E := by
    by_contra! large
    have both := Nat.mul_le_mul (show E+1 ≤ V.card by omega) half
    have total := Nat.mul_le_mul_right (h^2) both
    omega
  let T := missed p Q S
  have residual := (missed_count (p:=p) Q1 S)
  change T.card ≤ V.card*Q at residual
  have few : T.card ≤ E*Q := residual.trans (Nat.mul_le_mul_right Q exc)
  obtain ⟨T',g,sub',inj',placed,rest⟩ := partial_assignment T C (single p j)
  have full : T'=T := by
    apply Subset.antisymm sub'
    intro d hd
    by_contra unused
    have dom := mem_Icc.mp (mem_filter.mp hd).1
    let free := C \ T'.image g
    have avoid := empty_single prime jp (d:=d) (by omega) (by omega) free
      (fun b hb => by
        have t := mem_Icc.mp (mem_sdiff.mp (mem_sdiff.mp hb).1).1
        exact ⟨by omega,by omega⟩)
      (rest d (mem_sdiff.mpr ⟨hd,unused⟩))
    have cols := le_card_sdiff (T'.image g) C
    change C.card-(T'.image g).card ≤ free.card at cols
    have spent : (T'.image g).card ≤ E*Q := card_image_le.trans ((card_le_card sub').trans few)
    have dupper := Nat.div_le_div_left (a:=j) dom.1 (by decide)
    omega
  subst T'
  exact ⟨S,f,g,sub,inj,inside,inj',placed⟩

#print axioms two_passes
end Erdos142StepAssignment
