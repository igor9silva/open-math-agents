import MinimoComColunasProibidas

/-! Exact reach of a prescribed palette when each residue may be used once.
The longest covered prefix is |T|p+min T. -/
namespace Erdos142WindowTiling
open Finset
set_option maxHeartbeats 1900000

def Separate (p : ℕ) (T H : Finset ℕ) : Prop :=
  (∀ y∈H,y%p∈T) ∧ Set.InjOn (fun y : ℕ => y%p) H

theorem restrict_windows {p n N : ℕ} {H : Finset ℕ} (le_ : n≤N) (hit : Hits p N H) : Hits p n H :=
  fun s h => hit s (h.trans le_)

private theorem offset_mod {i p u : ℕ} (lt : u<p) : (i*p+u)%p=u := by
  simp [Nat.add_mod,Nat.mod_eq_of_lt lt]

theorem reach_palette {p : ℕ} (T : Finset ℕ) (nonempty : T.Nonempty) (inside : ∀ x∈T,x<p) :
    ∃ H : Finset ℕ,Separate p T H ∧ Hits p (T.card*p+T.min' nonempty) H := by
  let e := T.orderIsoOfFin rfl
  let u (i : Fin T.card) : ℕ := (e i.rev).val
  have belongs (i : Fin T.card) : u i∈T := (e i.rev).property
  have bound (i : Fin T.card) := inside _ (belongs i)
  have weak : Antitone u := fun _ _ h => e.monotone (Fin.rev_le_rev.mpr h)
  have low (i : Fin T.card) : T.min' nonempty≤u i := T.min'_le _ (belongs i)
  refine ⟨layout p T.card u,⟨?_,?_⟩,(layout_hits_iff (inside _ (T.min'_mem nonempty)) u bound).mpr ⟨weak,low⟩⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    simpa only [offset_mod (bound i)] using belongs i
  · intro y hy z hz eq
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    obtain ⟨j,_,rfl⟩:=mem_image.mp hz
    change (i.val*p+u i)%p=(j.val*p+u j)%p at eq
    rw [offset_mod (bound i),offset_mod (bound j)] at eq
    have same : i=j := Fin.rev_inj.mp (e.injective (Subtype.ext eq))
    rw [same]

theorem exact_distinct_horizon {p n : ℕ} (T : Finset ℕ) (nonempty : T.Nonempty) (inside : ∀ x∈T,x<p) :
    (∃ H : Finset ℕ,Separate p T H ∧ Hits p n H) ↔ n≤T.card*p+T.min' nonempty := by
  constructor
  · rintro ⟨H,sep,hits⟩
    by_contra! beyond
    let a:=T.min' nonempty
    have amem : a∈T := T.min'_mem nonempty
    have ap:=inside _ amem
    have cap : H.card≤T.card := card_le_card_of_injOn _ (fun _ h => sep.1 _ h) sep.2
    have fit : T.card*p+(a+1)≤n := by dsimp only [a];omega
    have lower:=tile_lower (restrict_windows fit hits)
    have card : H.card=T.card := by omega
    have surj : H.image (fun y => y%p)=T := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨y,hy,rfl⟩:=mem_image.mp hz
        exact sep.1 y hy
      · rw [card_image_of_injOn sep.2,card]
    obtain ⟨y,hy,res⟩:=mem_image.mp (surj.symm ▸ amem)
    by_cases partial_ : a+1<p
    · have free : Legal p ∅ H := by simp [Legal]
      obtain ⟨u,_,legal,form⟩:=(classify partial_ ∅ H).mp ⟨restrict_windows fit hits,card,free⟩
      rw [form] at hy
      obtain ⟨i,_,rfl⟩:=mem_image.mp hy
      have both:=mem_Ico.mp (mem_sdiff.mp (legal i)).1
      rw [offset_mod both.2] at res
      omega
    · have further : (T.card+1)*p+0≤n := by rw [Nat.add_mul,Nat.one_mul];omega
      have impossible:=tile_lower (restrict_windows further hits)
      omega
  · intro reachable
    obtain ⟨H,sep,hit⟩:=reach_palette T nonempty inside
    exact ⟨H,sep,restrict_windows reachable hit⟩

#print axioms exact_distinct_horizon
end Erdos142WindowTiling
