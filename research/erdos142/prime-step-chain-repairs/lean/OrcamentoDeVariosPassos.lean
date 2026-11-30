import ColunasLivresParaTodosOsCentros

/-! Allocate arbitrary distinct columns across a finite set of coprime steps.
The total budget saves one column per pair of centers at a useful distance. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 2000000

def slots (p : ℕ) (D X : Finset ℕ) := D.sigma (fun d => stepBlocks (p*d) X)
def repairBudget (p : ℕ) (D X : Finset ℕ) := ∑ d∈D,(X.card+(stepEnds (p*d) X).card)
def linkedPairs (p : ℕ) (D X : Finset ℕ) : Finset (ℕ×ℕ) :=
  (D.sigma (fun d => X.filter (fun x => x+p*d∈X))).image (fun t => (t.2,t.2+p*t.1))

theorem card_slots (p : ℕ) (D X : Finset ℕ) : (slots p D X).card=repairBudget p D X := by
  simp only [slots,card_sigma,repairBudget,count_step_blocks]

theorem budget_identity {p : ℕ} (hp : 0 < p) (D X : Finset ℕ) :
    repairBudget p D X+(linkedPairs p D X).card=2*X.card*D.card := by
  have inj : Function.Injective (fun t : (Σ _ : ℕ,ℕ) => (t.2,t.2+p*t.1)) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    change (x,x+p*a)=(y,y+p*b) at eq
    obtain ⟨rfl,tail⟩:=Prod.mk.inj eq
    have id:=Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel tail)
    subst b
    rfl
  rw [linkedPairs,card_image_of_injective _ inj,card_sigma,repairBudget,←sum_add_distrib]
  calc
    _=∑ _d∈D,2*X.card := by
      apply sum_congr rfl
      intro d _
      have total:=card_filter_add_card_filter_not (s:=X) (p:=fun x => x+p*d∈X)
      change X.card+(X.filter (fun x => x+p*d∉X)).card+(X.filter (fun x => x+p*d∈X)).card=2*X.card
      omega
    _=_ := by simp [Nat.mul_comm]

/-- Given as many available distinct physical columns as the stated budget,
one can repair all selected steps simultaneously with at most one hole in
each supplied column. No endpoint hypothesis is needed. -/
theorem many_prescribed {p N : ℕ} (hp : 2 ≤ p) (D X : Finset ℕ)
    (steps : ∀ d∈D,Nat.Coprime p d) (c : ZMod p) (base : ∀ x∈X,(x:ZMod p)=c)
    (V : Finset (ZMod p)) (free : c∉V) (budget : V.card=repairBudget p D X) :
    ∃ H:Finset ℕ,H⊆Icc 1 N ∧ (∀ d∈D,OrbitRepairs p d N X H) ∧
      H.image (fun y : ℕ => (y:ZMod p))⊆V ∧ Set.InjOn (fun y : ℕ => (y:ZMod p)) (H:Set ℕ) ∧
      H.card ≤ repairBudget p D X := by
  classical
  let S:=slots p D X
  have size : Fintype.card S=Fintype.card (V:Type) := by
    simpa only [Fintype.card_coe] using (card_slots p D X).trans budget.symm
  let e : S ≃ V := Fintype.equivOfCardEq size
  let colors (d : ℕ) := V.filter (fun v => ∃ h:v∈V, (e.symm ⟨v,h⟩).val.1=d)
  have partition (d : ℕ) (hd : d∈D) : (colors d).card=(stepBlocks (p*d) X).card := by
    let f (b : stepBlocks (p*d) X) : colors d :=
      let slot : S := ⟨⟨d,b.val⟩,mem_sigma.mpr ⟨hd,b.property⟩⟩
      ⟨(e slot).val,mem_filter.mpr ⟨(e slot).property,⟨(e slot).property,by simp [slot]⟩⟩⟩
    have bi : Function.Bijective f := by
      constructor
      · intro b b' eq
        have se := congrArg (fun s : colors d => s.val) eq
        have tags:=e.injective (Subtype.ext se)
        exact Subtype.ext (congrArg (fun s : S => s.val.2) tags)
      · rintro ⟨v,hv⟩
        obtain ⟨available,⟨hv',tag⟩⟩:=mem_filter.mp hv
        let z:=e.symm ⟨v,hv'⟩
        have hz : z.val.2∈stepBlocks (p*d) X := by
          have h: z.val.2∈stepBlocks (p*z.val.1) X := (mem_sigma.mp z.property).2
          change z.val.1=d at tag
          rwa [tag] at h
        refine ⟨⟨z.val.2,hz⟩,Subtype.ext ?_⟩
        let z' : S := ⟨⟨d,z.val.2⟩,mem_sigma.mpr ⟨hd,hz⟩⟩
        have eq : z'=z := by
          apply Subtype.ext
          exact Sigma.ext tag.symm (by rfl)
        change (e z').val=v
        rw [eq]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv'⟩)
    simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f bi)).symm
  have existsPer (d : ℕ) (hd : d∈D) : ∃ Y:Finset ℕ,Y⊆Icc 1 N ∧ OrbitRepairs p d N X Y ∧
      Y.image (fun y : ℕ => (y:ZMod p))⊆colors d ∧ Set.InjOn (fun y : ℕ => (y:ZMod p)) (Y:Set ℕ) := by
    obtain ⟨Y,inc,hit,allowed,inj,_⟩:=prescribed_orbit_columns hp (steps d hd) X c base (colors d)
      (fun mem => free (mem_filter.mp mem).1) ((partition d hd).trans (count_step_blocks _ _))
    exact ⟨Y,inc,hit,allowed,inj⟩
  let Y (d : ℕ) := if h:d∈D then Classical.choose (existsPer d h) else ∅
  have good (d : ℕ) (hd : d∈D) : Y d⊆Icc 1 N ∧ OrbitRepairs p d N X (Y d) ∧
      (Y d).image (fun y : ℕ => (y:ZMod p))⊆colors d ∧ Set.InjOn (fun y : ℕ => (y:ZMod p)) (Y d:Set ℕ) := by
    simpa only [Y,dif_pos hd] using Classical.choose_spec (existsPer d hd)
  let H:=D.biUnion Y
  have dis : Disjoint X H := by
    apply disjoint_left.mpr
    intro x hx inside
    obtain ⟨d,hd,hy⟩:=mem_biUnion.mp inside
    exact disjoint_left.mp (good d hd).2.1.1 hx hy
  have inV {y : ℕ} {d : ℕ} (hd : d∈D) (hy : y∈Y d) : (y:ZMod p)∈colors d :=
    (good d hd).2.2.1 (mem_image_of_mem _ hy)
  have total : H.image (fun y : ℕ => (y:ZMod p))⊆V := by
    intro v hv
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    obtain ⟨d,hd,mem⟩:=mem_biUnion.mp hy
    exact (mem_filter.mp (inV hd mem)).1
  have inj : Set.InjOn (fun y : ℕ => (y:ZMod p)) (H:Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨a,ha,xm⟩:=mem_biUnion.mp hx
    obtain ⟨b,hb,ym⟩:=mem_biUnion.mp hy
    obtain ⟨_,⟨vx,tx⟩⟩:=mem_filter.mp (inV ha xm)
    change (x:ZMod p)=(y:ZMod p) at eq
    have other : (x:ZMod p)∈colors b := by rw [eq];exact inV hb ym
    obtain ⟨_,⟨_,ty⟩⟩:=mem_filter.mp other
    have ab : a=b := tx.symm.trans ty
    rw [←ab] at ym
    exact (good a ha).2.2.2 xm ym eq
  refine ⟨H,?_,?_,total,inj,?_⟩
  · intro y hy
    obtain ⟨d,hd,mem⟩:=mem_biUnion.mp hy
    exact (good d hd).1 mem
  · intro d hd
    refine ⟨dis,?_⟩
    intro x hx s low high through
    obtain ⟨i,ip,mem⟩:=(good d hd).2.1.2 x hx s low high through
    exact ⟨i,ip,mem_biUnion.mpr ⟨d,hd,mem⟩⟩
  · rw [←budget,←card_image_of_injOn inj]
    exact card_le_card total

#print axioms budget_identity
#print axioms many_prescribed
end Erdos142ChainRepair
