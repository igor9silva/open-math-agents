import AndersonTransfer
import Representantes101

/-! Exact interval capacity on a fixed allowed support modulo 101.
`card_pack` and `pack_free_iff` are Connor Anderson's arbitrary-radix fiber theorem,
checked from public commit 410b63617430fabb2abfd802700a79294748e4f3. -/
namespace Erdos142FiberBounds
open Finset Erdos142Reduction Erdos142Classes Erdos142Cyclic Erdos142Seven
open scoped BigOperators

noncomputable abbrev r4 := Set.IsAPOfLengthFree.maxCard 4
def slots (q t : ℕ) (j : G) := if j.val<t then q+1 else q
def safeDomain (D : Finset G) (B : Finset ℕ) := ∀ x∈B, (x : G)∈D

private theorem to_safe {D : Finset G} (h : Free D) : safe 4 D := by
  intro a d hd run
  apply h a d hd
  exact ⟨by simpa using run 0,by simpa using run 1,by simpa using run 2,by simpa using run 3⟩

private theorem shift_iff (B : Finset ℕ) :
    ((B.image (·+1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 ↔
      (B : Set ℕ).IsAPOfLengthFree 4 := by
  refine (free_iff (by decide : 1 < (4 : ℕ)) _).trans
    (Iff.trans ?_ (free_iff (by decide : 1 < (4 : ℕ)) _).symm)
  constructor
  · intro hf a d hd run
    apply hf (a+1) d hd
    intro i hi
    exact mem_image.mpr ⟨_,run i hi,by omega⟩
  · intro hf a d hd run
    have base := run 0 (by decide)
    obtain ⟨x,hx,eq⟩ := mem_image.mp base
    have ax : x+1=a := by simpa using eq
    apply hf x d hd
    intro i hi
    obtain ⟨y,hy,e⟩ := mem_image.mp (run i hi)
    rwa [show x+i*d=y by omega]

private def sizes (n : ℕ) : Set ℕ := {Finset.card A | (A) (_ : A ⊆ Icc 1 n)
    (_ : (A : Set ℕ).IsAPOfLengthFree 4)}

private theorem bounded (n : ℕ) : BddAbove (sizes n) := by
  refine ⟨(Icc 1 n : Finset ℕ).card,?_⟩
  rintro _ ⟨A,h,_,rfl⟩
  exact card_le_card h

theorem range_le {A : Finset ℕ} {n : ℕ} (sub : A⊆range n)
    (good : (A : Set ℕ).IsAPOfLengthFree 4) : A.card≤r4 n := by
  change A.card ≤ sSup (sizes n)
  apply le_csSup (bounded n)
  refine ⟨A.image (·+1),?_,(shift_iff A).mpr good,card_image_of_injective _ (fun _ _ => Nat.succ.inj)⟩
  rintro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp (sub hy)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem range_attained (n : ℕ) : ∃ A : Finset ℕ, A⊆range n ∧
    (A : Set ℕ).IsAPOfLengthFree 4 ∧ A.card=r4 n := by
  have ne : (sizes n).Nonempty := by
    refine ⟨0,∅,by simp,?_,rfl⟩
    apply (free_iff (by decide : 1<4) _).mpr
    intro a d hd run
    simpa using run 0 (by decide)
  obtain ⟨S,hs,hf,sz⟩ := Nat.sSup_mem ne (bounded n)
  let A := S.image (·-1)
  have pos {x} (hx : x∈S) : 1≤x := (mem_Icc.mp (hs hx)).1
  have back : A.image (·+1)=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨y,h,rfl⟩ := mem_image.mp hy
      rwa [Nat.sub_add_cancel (pos h)]
    · intro hx
      exact mem_image.mpr ⟨x-1,mem_image.mpr ⟨x,hx,rfl⟩,Nat.sub_add_cancel (pos hx)⟩
  refine ⟨A,?_,(shift_iff A).mp (back.symm ▸ hf),?_⟩
  · rintro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have h := mem_Icc.mp (hs hy)
    exact mem_range.mpr (by omega)
  · have c := card_image_of_injective A (fun _ _ => Nat.succ.inj : Function.Injective (·+1))
    rw [back] at c
    exact c.symm.trans sz

private theorem packed {D : Finset G} {F : G → Finset ℕ} {x : ℕ} :
    x∈pack D F ↔ ∃ j∈D, ∃ a∈F j, 101*a+j.val=x := by simp [pack]

private theorem decomposition {x : ℕ} {j : G} (eq : (x : G)=j) :
    101*(x/101)+j.val=x := by
  subst j
  simp [ZMod.val_natCast,Nat.div_add_mod]

/-- Optimal capacity of [0,101q+t) on a prescribed four-progression-free residue support. -/
theorem fixed_capacity {D : Finset G} (good : Free D) (q t : ℕ) (ht : t≤101) :
    IsGreatest {v : ℕ | ∃ B : Finset ℕ, B⊆range (101*q+t) ∧
      (B : Set ℕ).IsAPOfLengthFree 4 ∧ safeDomain D B ∧ B.card=v}
      (∑ j∈D, r4 (slots q t j)) := by
  classical
  constructor
  · choose F room noAP size using fun j : G => range_attained (slots q t j)
    refine ⟨pack D F,?_,(pack_free_iff (by decide) D (to_safe good) F).mpr (fun j _ => noAP j),?_,?_⟩
    · rintro x hx
      obtain ⟨j,_,a,ha,rfl⟩ := packed.mp hx
      have l := mem_range.mp (room j ha)
      have v := ZMod.val_lt j
      unfold slots at l
      split at l <;> exact mem_range.mpr (by omega)
    · intro x hx
      obtain ⟨j,hj,a,_,rfl⟩ := packed.mp hx
      simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
        show ((101 : ℕ) : G)=0 by decide,zero_mul,zero_add] using hj
    · rw [card_pack]
      exact sum_congr rfl (fun j _ => size j)
  · rintro v ⟨B,room,noAP,support,rfl⟩
    let F (j : G) : Finset ℕ :=
      (B.filter (fun x : ℕ => (x : G)=j)).image (fun x : ℕ => x/101)
    have back : pack D F=B := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,_,_,ha,rfl⟩ := packed.mp hx
        obtain ⟨a,h,rfl⟩ := mem_image.mp ha
        obtain ⟨member,eq⟩ := mem_filter.mp h
        rwa [decomposition eq]
      · intro hx
        exact packed.mpr ⟨(x : G),support x hx,x/101,
          mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩,decomposition rfl⟩
    have freeF := (pack_free_iff (by decide) D (to_safe good) F).mp (back.symm ▸ noAP)
    calc
      B.card = ∑ j∈D, (F j).card := back ▸ card_pack D F
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        apply range_le _ (freeF j hj)
        rintro x hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        obtain ⟨member,eq⟩ := mem_filter.mp ha
        have l := mem_range.mp (room member)
        have split := decomposition eq
        have v := ZMod.val_lt j
        unfold slots
        split <;> exact mem_range.mpr (by omega)

theorem prefix_transfer {D : Finset G} (good : Free D) (q t : ℕ) (ht : t≤101) :
    (∑ j∈D, r4 (slots q t j)) ≤ r4 (101*q+t) := by
  obtain ⟨B,sub,free,_,sz⟩ := (fixed_capacity good q t ht).1
  exact sz ▸ range_le sub free

#print axioms fixed_capacity
#print axioms prefix_transfer
end Erdos142FiberBounds
