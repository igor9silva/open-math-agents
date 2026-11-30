import ReparosEmTodasAsLinhas

/-! Arbitrary prescribed physical residue classes, including truncated orbits.
With full interior room each of the assigned columns is used exactly once. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 1600000

theorem prescribed_orbit_columns {p d N : ℕ} (hp : 2 ≤ p) (cop : Nat.Coprime p d)
    (X : Finset ℕ) (c : ZMod p) (base : ∀ x ∈ X,(x : ZMod p)=c)
    (V : Finset (ZMod p)) (free : c ∉ V) (budget : V.card=X.card+(stepEnds (p*d) X).card) :
    ∃ H:Finset ℕ, H ⊆ Icc 1 N ∧ OrbitRepairs p d N X H ∧
      H.image (fun y : ℕ => (y : ZMod p)) ⊆ V ∧ Set.InjOn (fun y : ℕ => (y : ZMod p)) (H:Set ℕ) ∧
      ((∀ x ∈ X,(p-1)*d < x ∧ x+(p-1)*d ≤ N) → H.image (fun y : ℕ => (y : ZMod p))=V) := by
  classical
  let : NeZero p := ⟨by omega⟩
  let unit := ZMod.unitOfCoprime d cop.symm
  let label (v : ZMod p) := ((c-v)*(↑(unit⁻¹):ZMod p)).val
  have back (v : ZMod p) : (label v : ZMod p)*(d:ZMod p)=c-v := by
    simp only [label,ZMod.natCast_zmod_val]
    rw [←ZMod.coe_unitOfCoprime d cop.symm]
    change (c-v)*↑(unit⁻¹)*↑unit=c-v
    rw [mul_assoc,Units.inv_mul,mul_one]
  have injective : Function.Injective label := by
    intro v w eq
    have rev:=back v
    rw [eq,back w] at rev
    exact sub_right_inj.mp rev.symm
  let W := V.image label
  let B := stepBlocks (p*d) X
  have size : W.card=B.card := (card_image_of_injective _ injective).trans (budget.trans (count_step_blocks _ _).symm)
  let e : B ≃o W := (B.orderIsoOfFin rfl).symm.trans (W.orderIsoOfFin size)
  let u (b : ℕ) := if hb : b∈B then (e ⟨b,hb⟩).val else 0
  have coord (b : B) : u b.val=(e b).val := dif_pos b.property
  have value (b : ℕ) (hb : b∈B) : ∃ v∈V,u b=label v := by
    rw [coord ⟨b,hb⟩]
    obtain ⟨v,hv,eq⟩:=mem_image.mp (e ⟨b,hb⟩).property
    exact ⟨v,hv,eq.symm⟩
  have bounds (b : ℕ) (hb : b∈B) : 0 < u b ∧ u b < p := by
    obtain ⟨v,hv,eq⟩:=value b hb
    rw [eq]
    refine ⟨?_,ZMod.val_lt _⟩
    by_contra! zero
    have id:=back v
    rw [show label v=0 by omega,Nat.cast_zero,zero_mul] at id
    exact free ((sub_eq_zero.mp id.symm).symm ▸ hv)
  have weak (x : ℕ) (hx : x∈X) : u x ≤ u (x+p*d) := by
    have lo : x∈B := mem_union_left _ hx
    have hi : x+p*d∈B := mem_union_right _ (mem_image_of_mem _ hx)
    rw [coord ⟨x,lo⟩,coord ⟨x+p*d,hi⟩]
    exact e.monotone (show (⟨x,lo⟩:B)≤⟨x+p*d,hi⟩ by exact Nat.le_add_right _ _)
  let H:=orbitSites p d N X u
  have same : SameColumn p X := by
    intro x hx y hy
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp ((base _ hx).trans (base _ hy).symm)
  have atB (b : ℕ) (hb : b∈B) : (b:ZMod p)=c := by
    rcases mem_union.mp hb with hx|h
    · exact base _ hx
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      simp [base x hx]
  have repairs : OrbitRepairs p d N X H := orbit_covers hp cop same bounds weak
  have info {y : ℕ} (hy : y∈H) : ∃ b∈B,y+u b*d=b := by
    obtain ⟨member,within⟩:=mem_filter.mp hy
    obtain ⟨b,hb,eq⟩:=mem_image.mp member
    have pos : 1≤y := (mem_Icc.mp within).1
    exact ⟨b,hb,by omega⟩
  have subset : H.image (fun y : ℕ => (y : ZMod p))⊆V := by
    intro v hv
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    obtain ⟨b,hb,eq⟩:=info hy
    obtain ⟨v,hv,choice⟩:=value b hb
    have id:=congrArg (fun n : ℕ => (n:ZMod p)) eq
    change ((y+u b*d : ℕ):ZMod p)=b at id
    rw [Nat.cast_add,Nat.cast_mul,choice,back v,atB b hb] at id
    have yv : (y:ZMod p)=v := by linear_combination id
    rwa [yv]
  have inj : Set.InjOn (fun y : ℕ => (y:ZMod p)) (H:Set ℕ) := by
    intro y hy z hz eq
    obtain ⟨b,hb,byb⟩:=info hy
    obtain ⟨a,ha,bza⟩:=info hz
    have sameSites : Nat.ModEq p y z := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    have offsetsEq : Nat.ModEq p (u b*d) (u a*d) := by
      apply Nat.ModEq.add_left_cancel sameSites
      rw [byb,bza]
      exact one_column_blocks same b hb a ha
    have ue: u b=u a := (Nat.ModEq.cancel_right_of_coprime cop offsetsEq).eq_of_lt_of_lt
      (bounds b hb).2 (bounds a ha).2
    rw [coord ⟨b,hb⟩,coord ⟨a,ha⟩] at ue
    have ba:=congrArg Subtype.val (e.injective (Subtype.ext ue))
    change b=a at ba
    subst a
    omega
  refine ⟨H,fun _ hy => (mem_filter.mp hy).2,repairs,subset,inj,?_⟩
  intro room
  apply eq_of_subset_of_card_le subset
  rw [card_image_of_injOn inj,budget]
  exact orbit_lower hp cop same room repairs

#print axioms prescribed_orbit_columns
end Erdos142ChainRepair
