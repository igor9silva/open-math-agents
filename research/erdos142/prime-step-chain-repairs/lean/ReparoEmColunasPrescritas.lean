import TodosOsReparosMinimos

/-! Use one hole in each member of an arbitrary prescribed set of nonzero
offsets. The offsets can be assigned in decreasing order across all blocks. -/
namespace Erdos142ChainRepair
open Finset

theorem residue_chosen {p : ℕ} {J : Finset ℕ} {u : ℕ→ℕ} (bounds : inRange p J u)
    {k : ℕ} (hk : k∈blocks J) : (k*p+u k)%p=u k := by
  simp [Nat.add_mod,Nat.mod_eq_of_lt (bounds k hk).2]

theorem prescribed_columns (p : ℕ) (J V : Finset ℕ) (legal : ∀ v∈V,0<v ∧ v<p)
    (size : V.card=J.card+(ends J).card) :
    ∃ H:Finset ℕ, Repairs p J H ∧ H.card=V.card ∧
      H.image (fun y => y%p)=V ∧ Set.InjOn (fun y => y%p) (H:Set ℕ) := by
  let B := blocks J
  let src := B.orderIsoOfFin rfl
  let dst := V.orderIsoOfFin (size.trans (count_blocks J).symm)
  let e : B ≃ V := (src.symm.toEquiv.trans Fin.revPerm).trans dst.toEquiv
  let u (k : ℕ) := if hk : k∈B then (e ⟨k,hk⟩).val else 0
  have coord (k : B) : u k.val=(e k).val := dif_pos k.property
  have bounds : inRange p J u := by
    intro k hk
    rw [coord ⟨k,hk⟩]
    exact legal _ (e ⟨k,hk⟩).property
  have weak : compatible J u := by
    intro j hj
    have lo : j∈B := mem_union_left _ hj
    have hi : j+1∈B := mem_union_right _ (mem_image_of_mem _ hj)
    rw [coord ⟨j+1,hi⟩,coord ⟨j,lo⟩]
    apply dst.monotone
    apply Fin.rev_le_rev.mpr
    exact src.symm.monotone (show (⟨j,lo⟩:B)≤⟨j+1,hi⟩ by exact Nat.le_succ j)
  refine ⟨chosen p J u,(chosen_iff bounds).mpr weak,(card_chosen bounds).trans size.symm,?_,?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hy
      rw [residue_chosen bounds hk,coord ⟨k,hk⟩]
      exact (e ⟨k,hk⟩).property
    · intro hv
      let k := e.symm ⟨v,hv⟩
      refine mem_image.mpr ⟨k.val*p+u k.val,mem_image_of_mem _ k.property,?_⟩
      rw [residue_chosen bounds k.property,coord k]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
  · intro y hy z hz eq
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hy
    obtain ⟨l,hl,rfl⟩:=mem_image.mp hz
    change (k*p+u k)%p=(l*p+u l)%p at eq
    rw [residue_chosen bounds hk,residue_chosen bounds hl,coord ⟨k,hk⟩,coord ⟨l,hl⟩] at eq
    have same := congrArg Subtype.val (e.injective (Subtype.ext eq))
    change k=l at same
    rw [same]

#print axioms prescribed_columns
end Erdos142ChainRepair
