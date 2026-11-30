import AtribuicaoDosPassos

/-! A set of available columns may be anywhere among the nonzero residues.
Reserve a fixed tail of multipliers for anchor positions below the top row. -/
namespace Erdos142BandAssignment
open Finset Erdos142ColumnMatching Erdos142PartialMatching Erdos142GroupedSteps Erdos142UnmatchedSteps
set_option maxHeartbeats 1800000

def shortEdge (p s d b : ℕ) : Prop := ∃ l,1 ≤ l ∧ l ≤ p-1-s ∧
    (b:ZMod p) = -((l:ZMod p)*d)

theorem empty_short {p s d : ℕ} (prime : p.Prime) (sp : s < p) (d1 : 0 < d) (dp : d < p)
    (B : Finset ℕ) (fit : ∀ b∈B,0 < b ∧ b < p)
    (no : ∀ b∈B,¬shortEdge p s d b) : B.card ≤ s := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  let idx (b : ℕ) := (-(b:ZMod p)/(d:ZMod p)).val
  have d0 := nonzero d1 dp
  have invert (b : ℕ) : (b:ZMod p) = -((idx b:ZMod p)*d) := by
    dsimp [idx]; rw [ZMod.natCast_zmod_val]; field_simp
  have inject : Set.InjOn idx (B:Set ℕ) := by
    intro a ha b hb eq
    apply natural_injective (fit a ha).2 (fit b hb).2
    rw [invert a,eq,←invert b]
  have sub : B.image idx ⊆ Icc (p-s) (p-1) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have lt_ : idx b < p := ZMod.val_lt _
    have nz := div_ne_zero (neg_ne_zero.mpr (nonzero (fit b hb).1 (fit b hb).2)) d0
    have positive : 0 < idx b := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr nz)
    have forbid : ¬idx b ≤ p-1-s := fun cap => no b hb ⟨idx b,positive,cap,invert b⟩
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have raw := card_le_card sub
  rw [card_image_of_injOn inject,Nat.card_Icc,show p-1+1=p by omega,Nat.sub_sub_self sp.le] at raw
  exact raw

theorem assign {p Q h s E : ℕ} (prime : p.Prime) (Q1 : 0 < Q) (Qp : Q < p)
    (hp : h < p) (sp : s < p) (B : Finset ℕ) (fit : ∀ b∈B,0 < b ∧ b < p)
    (size : s+(groups p Q).card+E*Q < B.card) (mix : p^3 < (E+1)*s*h^2) :
    ∃ S : Finset ℕ,∃ f g : ℕ → ℕ,S ⊆ groups p Q ∧ Set.InjOn f (S:Set ℕ) ∧
      (∀ u∈S,f u∈B ∧ shared p Q h u (f u)) ∧ Set.InjOn g (missed p Q S:Set ℕ) ∧
      ∀ d∈missed p Q S,g d∈B \ S.image f ∧ shortEdge p s d (g d) := by
  classical
  let U := groups p Q
  obtain ⟨S,f,sub,inj,inside,none⟩ := partial_assignment U B (shared p Q h)
  let V := U \ S
  let C := B \ S.image f
  have used : (S.image f).card ≤ U.card := card_image_le.trans (card_le_card sub)
  have avail := le_card_sdiff (S.image f) B
  change B.card-(S.image f).card ≤ C.card at avail
  change s+U.card+E*Q < B.card at size
  have left : s ≤ C.card := by omega
  have count := empty_shared prime Q1 Qp hp V C (by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    have dom := mem_Icc.mp hd
    exact representative_small dom.1 (by omega)) (fun b hb => (fit b (mem_sdiff.mp hb).1).2) none
  have exc : V.card ≤ E := by
    by_contra! large
    have cap := Nat.mul_le_mul_right (h^2) (Nat.mul_le_mul (show E+1 ≤ V.card by omega) left)
    omega
  let T := missed p Q S
  have residual := missed_count (p:=p) Q1 S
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

#print axioms assign
end Erdos142BandAssignment
