import LivroDosPeriodosMenores101

/-! Shift the least digit to zero while keeping both cyclic constraints.
The finite-page classification therefore applies to every interval cut. -/
namespace Erdos142TranslatedCuts
open Finset Erdos142Reduction Erdos142CutPages Erdos142Periodic Erdos142Transfer
open Erdos142SharedDigits (ordinary)
open Erdos142Classes (representative)

def lower (S : Finset ℕ) (c : ℕ) := S.image (fun y=>y-c)

theorem lower_cyclic (m c : ℕ) (S : Finset ℕ) (floor_ : ∀y∈S,c≤y)
    (fit : S⊆range m) (cyc : CyclicFree 4 m (Lift (S:Set ℕ))) :
    CyclicFree 4 m (Lift ((lower S c):Set ℕ)) := by
  rintro ⟨a,d,na,ma,hd,dm,terms_⟩
  have pos : (0:ℤ)<m := by omega
  apply cyc
  refine ⟨(a+c)%m,d,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos,hd,dm,?_⟩
  intro j hj hi
  obtain ⟨t,ht,eq⟩:=terms_ j hj hi
  obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
  have sub : (y:ℤ)-c=(a+j*d)%m := by
    change ((y-c:ℕ):ℤ)=_ at eq
    rwa [Nat.cast_sub (floor_ y hy)] at eq
  refine ⟨y,hy,?_⟩
  have small : (y:ℤ)<m := by exact_mod_cast mem_range.mp (fit hy)
  calc
    (y:ℤ)=((a+j*d)%m+c)%m := by
      rw [←sub,sub_add_cancel,Int.emod_eq_of_lt (by positivity) small]
    _ = (a+j*d+c)%m := Int.emod_add_emod _ _ _
    _ = (a+c+j*d)%m := by rw [add_right_comm a]
    _ = ((a+c)%m+j*d)%m := (Int.emod_add_emod _ _ _).symm

theorem all_translates (i : Fin 16) (u v : G) (m : ℕ) (S : Finset ℕ)
    (checked : page i u.val=true) (short : m<101) (fits : S⊆range m)
    (large : 28≤S.card) (free : CyclicFree 4 m (Lift (S:Set ℕ)))
    (contained : S.image (fun x : ℕ=>(x:G))⊆Erdos142Moments.image (representative i) u v) :
    m=99 ∧ ∃j : Fin 4, ∃c : ℕ,S=(ordinary j).image (·+c) := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let c:=S.min' ne
  have floor_ (x : ℕ) (hx : x∈S) : c≤x := S.min'_le x hx
  let T:=lower S c
  have anchored : 0∈T := mem_image.mpr ⟨c,S.min'_mem ne,Nat.sub_self c⟩
  have room : T⊆range m := by
    intro x h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp h
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (fits hy)))
  have sz : T.card=S.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    change x-c=y-c at eq
    have a:=floor_ x hx
    have b:=floor_ y hy
    omega
  have subset_ : T.image (fun x : ℕ=>(x:G))⊆Erdos142Moments.image (representative i) u (v-c) := by
    intro s h
    obtain ⟨t,ht,rfl⟩:=mem_image.mp h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
    obtain ⟨r,hr,eq⟩:=mem_image.mp (contained (mem_image_of_mem _ hy))
    refine mem_image.mpr ⟨r,hr,?_⟩
    rw [Nat.cast_sub (floor_ y hy)]
    change u*r+v=(y:G) at eq
    linear_combination eq
  obtain ⟨eq,j,hj⟩:=classify i u (v-c) m T checked short room anchored (sz ▸ large)
    (lower_cyclic m c S floor_ fits free) subset_
  refine ⟨eq,j,c,?_⟩
  rw [←hj]
  ext x
  constructor
  · intro hx
    exact mem_image.mpr ⟨x-c,mem_image_of_mem _ hx,Nat.sub_add_cancel (floor_ _ hx)⟩
  · intro h
    obtain ⟨t,ht,rfl⟩:=mem_image.mp h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
    rwa [Nat.sub_add_cancel (floor_ _ hy)]

#print axioms all_translates
end Erdos142TranslatedCuts
