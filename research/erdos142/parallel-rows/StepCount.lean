import PrimitiveSteps

namespace ParallelRows.Menus
open Finset
set_option maxHeartbeats 1500000

noncomputable def failed (k H : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 H).powerset.filter fun S => S.Nonempty ∧ Blocked k S

private def family (H : ℕ) (P : Finset ℕ) :=
  (Icc 1 (H/P.sup id)).image (fun a => dilate a P)

theorem extrema {T P : Finset ℕ} (tp : ∀ t ∈ T, 0<t) (hp : P ∈ shapes T) :
    P.sup id ∈ P ∧ 0 < P.sup id ∧ P.sup id ∣ T.lcm id := by
  have data := shape_data tp hp
  obtain ⟨x,hx,eq⟩ := P.exists_mem_eq_sup data.2.1 id
  exact ⟨eq ▸ hx,eq ▸ data.2.2.1 x hx⟩

private theorem families {k : ℕ} (hk : 3≤k) (H : ℕ) :
    failed k H = (shapes (factors (k/2))).biUnion (family H) := by
  classical
  ext S
  constructor
  · intro hs
    obtain ⟨all,ne,bad⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp all
    have pos (s : ℕ) (h : s ∈ S) : 0<s := (mem_Icc.mp (sub h)).1
    have common := (blocked_iff_common hk pos).mp bad
    obtain ⟨P,hp,a,ha,rfl⟩ := (common_iff_shapes (fun _ => factors_positive) ne pos).mp common
    obtain ⟨hit,mp,_⟩ := extrema (fun _ => factors_positive) hp
    have cap := (mem_Icc.mp (sub (mem_image.mpr ⟨P.sup id,hit,rfl⟩))).2
    exact mem_biUnion.mpr ⟨P,hp,mem_image.mpr
      ⟨a,mem_Icc.mpr ⟨ha,(Nat.le_div_iff_mul_le mp).mpr cap⟩,rfl⟩⟩
  · intro hs
    obtain ⟨P,hp,used⟩ := mem_biUnion.mp hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp used
    obtain ⟨ap,limit⟩ := mem_Icc.mp ha
    have data := shape_data (fun _ => factors_positive) hp
    have pos (x : ℕ) (hx : x∈dilate a P) : 0<x := by
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact Nat.mul_pos ap (data.2.2.1 s hs).1
    have ne : (dilate a P).Nonempty := data.2.1.image _
    have common := (common_iff_shapes (fun _ => factors_positive) ne pos).mpr ⟨P,hp,a,ap,rfl⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,ne,(blocked_iff_common hk pos).mpr common⟩
    intro x hx
    refine mem_Icc.mpr ⟨pos _ hx,?_⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact (Nat.mul_le_mul_left a (le_sup (f:=id) hs)).trans
      ((Nat.le_div_iff_mul_le (extrema (fun _ => factors_positive) hp).2.1).mp limit)

theorem failure_count {k : ℕ} (hk : 3≤k) (H : ℕ) :
    (failed k H).card = ∑ P ∈ shapes (factors (k/2)), H/P.sup id := by
  classical
  rw [families hk,card_biUnion]
  · apply sum_congr rfl
    intro P hp
    have inj : Function.Injective (fun a => dilate a P) := by
      intro a b eq
      have g := congrArg (fun S : Finset ℕ => S.gcd id) eq
      simpa only [gcd_dilate,(shape_data (fun _ => factors_positive) hp).1,Nat.mul_one] using g
    simp [family,card_image_of_injective _ inj,Nat.card_Icc]
  · intro P hp R hr ne
    apply disjoint_left.mpr
    intro S hP hR
    obtain ⟨a,ap,e⟩ := mem_image.mp hP
    obtain ⟨b,bp,f⟩ := mem_image.mp hR
    have sh := congrArg primitive (e.trans f.symm)
    rw [primitive_dilate (mem_Icc.mp ap).1,primitive_dilate (mem_Icc.mp bp).1] at sh
    apply ne
    simpa [primitive,(shape_data (fun _ => factors_positive) hp).1,
      (shape_data (fun _ => factors_positive) hr).1] using sh

/-- At height H+1 the new dilations are exactly those with primitive maximum dividing H+1. -/
theorem increment {k : ℕ} (hk : 3≤k) (H : ℕ) :
    (failed k (H+1)).card - (failed k H).card =
      ((shapes (factors (k/2))).filter (fun P => P.sup id ∣ H+1)).card := by
  classical
  rw [failure_count hk,failure_count hk]
  simp_rw [Nat.succ_div]
  rw [sum_add_distrib,Nat.add_sub_cancel_left]
  exact (Finset.card_filter _ _).symm

#print axioms failure_count
#print axioms increment
end ParallelRows.Menus
