import FibrasCiclicas
import SextasPotencias3259
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! Exact extremizers among subsets whose low residues lie in the specified
sixth-power support. A choice records the two retained positions in each fibre. -/
namespace ThreeLayerChoices
open Finset Erdos142Periodic Erdos142Transfer
set_option maxRecDepth 10000

abbrev Low := ↥SextasPotencias3259.S
abbrev Row := {T : Finset (Fin 3) // T.card=2}
abbrev Choice := Low → Row

private theorem low_bound (r : Low) : r.val < 3259 := by
  have h := mem_range.mp (mem_filter.mp r.property).1
  omega

attribute [local irreducible] SextasPotencias3259.S

def code (r : Low) (i : Fin 3) : ℕ := r.val+3259*i.val
def cell (c : Choice) (r : Low) := (c r).val.image (code r)
def pack (c : Choice) := SextasPotencias3259.S.attach.biUnion (cell c)

private theorem code_inj {r s : Low} {i j : Fin 3} (h : code r i=code s j) :
    r=s ∧ i=j := by
  have hr := low_bound r
  have hs := low_bound s
  dsimp [code] at h
  exact ⟨Subtype.ext (by omega),Fin.ext (by omega)⟩

private theorem packed {c : Choice} {x : ℕ} : x∈pack c ↔
    ∃ (r : Low) (i : Fin 3), i∈(c r).val ∧ code r i=x := by simp [pack,cell]

private theorem at_cell {c : Choice} {r : Low} {i : Fin 3} :
    code r i∈pack c ↔ i∈(c r).val := by
  constructor
  · intro h
    obtain ⟨s,j,hj,e⟩ := (packed (c:=c) (x:=code r i)).mp h
    obtain ⟨rfl,rfl⟩ := code_inj e
    exact hj
  · intro hi
    exact (packed (c:=c)).mpr ⟨r,i,hi,rfl⟩

theorem pack_injective : Function.Injective pack := by
  intro c c' h
  funext r
  apply Subtype.ext
  ext i
  change i∈(c r).val ↔ i∈(c' r).val
  rw [←at_cell,←at_cell,h]

theorem size (c : Choice) : (pack c).card=1088 := by
  have cellSize (r : Low) : (cell c r).card=2 := by
    rw [cell,card_image_of_injective _ (fun _ _ h => (code_inj h).2)]
    exact (c r).property
  rw [pack,card_biUnion]
  · simp [cellSize,SextasPotencias3259.size]
  · intro r _ s _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact hne (code_inj hj).1.symm

def supported (U : Finset ℕ) := ∀ x∈U, x<9777 ∧ x%3259∈SextasPotencias3259.S

theorem in_domain (c : Choice) : supported (pack c) := by
  intro x hx
  obtain ⟨r,i,_,rfl⟩ := (packed (c:=c) (x:=x)).mp hx
  have hr := low_bound r
  have hi := i.isLt
  dsimp [code]
  exact ⟨by omega,by rw [show (r.val+3259*i.val)%3259=r.val by omega]; exact r.property⟩

private theorem safe_three (A : Set ℤ) : CyclicFree 4 3 A ↔ ¬(0∈A ∧ 1∈A ∧ 2∈A) := by
  constructor
  · intro safe ⟨h0,h1,h2⟩
    apply safe
    refine ⟨0,1,by decide,by decide,by decide,by decide,?_⟩
    intro j hj hk
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h|h <;>
      subst j <;> norm_num <;> assumption
  · intro proper ⟨a,d,ha0,ha1,hd0,hd1,run⟩
    apply proper
    have h0 := run 0 (by decide) (by decide)
    have h1 := run 1 (by decide) (by decide)
    have h2 := run 2 (by decide) (by decide)
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with ha|ha|ha <;> subst a <;>
      rcases (show d=1 ∨ d=2 by omega) with hd|hd <;> subst d <;>
      norm_num at h0 h1 h2 <;> exact ⟨by assumption,by assumption,by assumption⟩

private def high (c : Choice) (z : ℤ) : Set ℤ :=
  {y | ∃ (r : Low) (i : Fin 3), (r.val:ℤ)=z ∧ i∈(c r).val ∧ (i.val:ℤ)=y}

private theorem high_at {c : Choice} {r : Low} {i : Fin 3} :
    (i.val:ℤ)∈high c (r.val:ℤ) ↔ i∈(c r).val := by
  constructor
  · rintro ⟨s,j,hs,hj,he⟩
    obtain rfl : s=r := Subtype.ext (by exact_mod_cast hs)
    obtain rfl : j=i := Fin.ext (by exact_mod_cast he)
    exact hj
  · intro h
    exact ⟨r,i,rfl,h,rfl⟩

theorem cyclic (c : Choice) : CyclicFree 4 9777 (Lift (pack c : Set ℕ)) := by
  have independent := (CyclicDigitFibers.safe_iff (p:=3259) (q:=3) (k:=4)
    (by decide) (by decide) (by decide) SextasPotencias3259.cyclic (high c)).2
  have safe : CyclicFree 4 (3259*3) (CyclicDigitFibers.region 3259
      (Lift (SextasPotencias3259.S : Set ℕ)) (high c)) := by
    apply independent
    rintro _ _ _ ⟨v,hv,rfl⟩
    let r : Low := ⟨v,hv⟩
    apply (safe_three _).2
    rintro ⟨h0,h1,h2⟩
    have e0 := (high_at (c:=c) (r:=r) (i:=0)).mp h0
    have e1 := (high_at (c:=c) (r:=r) (i:=1)).mp h1
    have e2 := (high_at (c:=c) (r:=r) (i:=2)).mp h2
    have full : (c r).val=univ := by
      apply eq_univ_iff_forall.mpr
      intro i
      fin_cases i <;> assumption
    have sz := (c r).property
    rw [full] at sz
    simp at sz
  rintro ⟨a,d,a0,a1,d0,d1,run⟩
  apply safe
  refine ⟨a,d,a0,a1,d0,d1,?_⟩
  intro j hj hk
  obtain ⟨v,hv,eq⟩ := run j hj hk
  change (v:ℤ)=(a+j*d)%9777 at eq
  change (a+j*d)%9777∈CyclicDigitFibers.region 3259 _ _
  rw [←eq]
  obtain ⟨r,i,hi,rfl⟩ := (packed (c:=c) (x:=v)).mp hv
  have rb := low_bound r
  have hr : ((code r i:ℕ):ℤ)%3259=(r.val:ℤ) := by unfold code; push_cast; omega
  have hq : ((code r i:ℕ):ℤ)/3259=(i.val:ℤ) := by unfold code; push_cast; omega
  exact ⟨hr.symm ▸ ⟨r.val,r.property,rfl⟩, by rw [hr,hq]; exact high_at.mpr hi⟩

private def rows (U : Finset ℕ) (r : Low) := univ.filter fun i : Fin 3 => code r i∈U

private theorem row_cap {U : Finset ℕ} (hf : CyclicFree 4 9777 (Lift (U : Set ℕ)))
    (r : Low) : (rows U r).card≤2 := by
  by_contra! more
  have cap := card_le_univ (rows U r)
  have all : rows U r=univ := eq_univ_of_card _ (le_antisymm cap (by
    change 3≤(rows U r).card
    omega))
  have inside (i : Fin 3) : ((code r i:ℕ):ℤ)∈Lift (U : Set ℕ) :=
    ⟨code r i,(mem_filter.mp (show i∈rows U r by rw [all]; simp)).2,rfl⟩
  apply hf
  have rb := low_bound r
  refine ⟨r.val,3259,by positivity,by omega,by decide,by decide,?_⟩
  intro j hj hk
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h|h
  · convert inside 0 using 1
    norm_num [h,code]
    omega
  · convert inside 1 using 1
    norm_num [h,code]
    omega
  · convert inside 2 using 1
    norm_num [h,code]
    omega
  · convert inside 0 using 1
    norm_num [h,code]
    omega

theorem extends_to_choice {U : Finset ℕ} (dom : supported U)
    (hf : CyclicFree 4 9777 (Lift (U : Set ℕ))) : ∃ c : Choice, U ⊆ pack c := by
  choose T contains count using fun r : Low => Finset.exists_superset_card_eq (row_cap hf r)
    (by decide : 2≤Fintype.card (Fin 3))
  let c : Choice := fun r => ⟨T r,count r⟩
  refine ⟨c,?_⟩
  intro x hx
  obtain ⟨room,low⟩ := dom x hx
  let r : Low := ⟨x%3259,low⟩
  let i : Fin 3 := ⟨x/3259,by omega⟩
  have eq : code r i=x := by dsimp [code,r,i]; omega
  apply (packed (c:=c)).mpr
  refine ⟨r,i,contains r ?_,eq⟩
  exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hx⟩

theorem upper {U : Finset ℕ} (dom : supported U)
    (hf : CyclicFree 4 9777 (Lift (U : Set ℕ))) : U.card≤1088 := by
  obtain ⟨c,hc⟩ := extends_to_choice dom hf
  exact (card_le_card hc).trans_eq (size c)

noncomputable def family : Finset (Finset ℕ) := univ.image pack

theorem membership (U : Finset ℕ) : U∈family ↔
    supported U ∧ CyclicFree 4 9777 (Lift (U : Set ℕ)) ∧ U.card=1088 := by
  constructor
  · rintro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    exact ⟨in_domain c,cyclic c,size c⟩
  · rintro ⟨dom,hf,sz⟩
    obtain ⟨c,hc⟩ := extends_to_choice dom hf
    exact mem_image.mpr ⟨c,mem_univ _,(eq_of_subset_of_card_le hc (by rw [size,sz])).symm⟩

theorem count : family.card=3^544 := by
  rw [family,card_image_of_injective _ pack_injective,card_univ]
  change Fintype.card (Low → Row)=_
  rw [Fintype.card_fun,Fintype.card_coe,SextasPotencias3259.size]
  have h : Fintype.card Row=3 := by rw [Fintype.card_finset_len]; decide
  rw [h]

#print axioms upper
#print axioms membership
#print axioms count
end ThreeLayerChoices
