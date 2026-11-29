import RetanguloDeColunas

/-! Finite input for 555tery's adaptive grouping construction (research
log 9). Different group labels can have the same residue. Counting the
quotient s/d bounds the number of assigned steps without a divisor estimate.
https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649 -/
namespace Erdos142Adaptive
open Finset Erdos142ColumnMatching
set_option maxHeartbeats 2200000

def steps (p : ℕ) := Icc 2 (p-1)
def labels (p : ℕ) (g : ℕ → ℕ) := (steps p).image g
def unassigned (p : ℕ) (g : ℕ → ℕ) (S : Finset ℕ) := (steps p).filter (fun d => g d∉S)

structure Grouping (p Q : ℕ) (g : ℕ → ℕ) : Prop where
  multiple : ∀ d∈steps p,d ∣ g d
  unit : ∀ d∈steps p,0 < g d%p
  stretch : ∀ d∈steps p,g d/d ≤ Q

theorem quotient_pos {p Q : ℕ} {g : ℕ → ℕ} (grp : Grouping p Q g) {d : ℕ} (hd : d∈steps p) :
    0 < g d/d := by
  have mul_ := Nat.div_mul_cancel (grp.multiple d hd)
  have pos := grp.unit d hd
  apply Nat.pos_of_ne_zero
  intro z
  rw [z,zero_mul] at mul_
  simp [←mul_] at pos

theorem label_bound {p Q : ℕ} {g : ℕ → ℕ} (prime : p.Prime) (grp : Grouping p Q g)
    {u : ℕ} (hu : u∈labels p g) : u<p*Q := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
  have dmax := (mem_Icc.mp hd).2
  have qp := quotient_pos grp hd
  have q := grp.stretch d hd
  have dp : d<p := by have := prime.pos;omega
  calc
    g d = d*(g d/d) := by rw [mul_comm,Nat.div_mul_cancel (grp.multiple d hd)]
    _ < p*(g d/d) := Nat.mul_lt_mul_of_pos_right dp qp
    _ ≤ _ := Nat.mul_le_mul_left p q

theorem missed_le {p Q : ℕ} {g : ℕ → ℕ} (grp : Grouping p Q g) (S : Finset ℕ) :
    (unassigned p g S).card ≤ (labels p g \ S).card*Q := by
  let T := unassigned p g S
  let code (d : ℕ) := (g d,g d/d)
  have unique : Set.InjOn code (T:Set ℕ) := by
    intro d hd e he eq
    have dm := (mem_filter.mp hd).1
    have em := (mem_filter.mp he).1
    have a : g d=g e := congrArg Prod.fst eq
    have b : g d/d=g e/e := congrArg Prod.snd eq
    have x := Nat.div_mul_cancel (grp.multiple d dm)
    have y := Nat.div_mul_cancel (grp.multiple e em)
    rw [←b,←a] at y
    exact Nat.eq_of_mul_eq_mul_left (quotient_pos grp dm) (x.trans y.symm)
  have sub : T.image code ⊆ (labels p g \ S) ×ˢ Icc 1 Q := by
    intro v hv;obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    obtain ⟨dm,abs⟩ := mem_filter.mp hd
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ dm,abs⟩,
      mem_Icc.mpr ⟨quotient_pos grp dm,grp.stretch d dm⟩⟩
  simpa only [card_image_of_injOn unique,card_product,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub

theorem lifted_incidence {p Q h : ℕ} (prime : p.Prime) (hp : h<p) (U B : Finset ℕ)
    (units : ∀ s∈U,0 < s%p ∧ s<p*Q) (fit : ∀ b∈B,b<p)
    (no : ∀ s∈U,∀ b∈B,¬shared p 1 h s b) : U.card*B.card*h^2 ≤ Q*p^3 := by
  let residues := U.image (·%p)
  let code (s : ℕ) := (s%p,s/p)
  have unique : Function.Injective code := by
    intro a b eq
    have ra : a%p=b%p := congrArg Prod.fst eq
    have qa : a/p=b/p := congrArg Prod.snd eq
    have ha := Nat.mod_add_div a p
    rw [ra,qa,Nat.mod_add_div] at ha
    exact ha.symm
  have sub : U.image code ⊆ residues ×ˢ range Q := by
    intro z hz;obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_range.mpr ((Nat.div_lt_iff_lt_mul prime.pos).mpr
      (by simpa only [Nat.mul_comm] using (units u hu).2))⟩
  have card_ := card_le_card sub
  rw [card_image_of_injective _ unique,card_product,card_range] at card_
  have inc := empty_shared prime (Q:=1) (by decide) prime.one_lt hp residues B (by
    intro r hr;obtain ⟨s,hs,rfl⟩ := mem_image.mp hr;exact ⟨(units s hs).1,Nat.mod_lt _ prime.pos⟩) fit (by
    intro r hr b hb edge;obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    apply no s hs b hb
    simpa only [shared,ZMod.natCast_mod] using edge)
  calc
    _ ≤ (residues.card*Q)*B.card*h^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_)
    _ = Q*(residues.card*B.card*h^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left Q inc

#print axioms missed_le
#print axioms lifted_incidence
end Erdos142Adaptive
