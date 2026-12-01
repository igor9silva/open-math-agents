import FailedMenus

/-! Exact enumeration of the nonempty insufficient menus contained in [1,H]. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def failed (H : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 H).powerset.filter fun S => S.Nonempty ∧ ¬legal S

private def family (H : ℕ) (P : Finset ℕ) :=
  (Icc 1 (H/P.sup id)).image (fun k => scale k P)

private theorem extrema {P : Finset ℕ} (p : P ∈ shapes) : P.sup id ∈ P ∧ 0 < P.sup id := by
  obtain ⟨x, hx, ex⟩ := P.exists_mem_eq_sup (shape_data P p).2.1 id
  exact ⟨ex ▸ hx, ex ▸ (shape_data P p).2.2.1 x hx⟩

private theorem families (H : ℕ) : failed H = shapes.biUnion (family H) := by
  classical
  ext S
  constructor
  · intro hs
    obtain ⟨all, nonempty, bad⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp all
    have pos (s : ℕ) (h : s ∈ S) : 0<s := (mem_Icc.mp (sub h)).1
    obtain ⟨P, hp, k, hk, rfl⟩ := (bad_classification nonempty pos).mp bad
    obtain ⟨hm, mp⟩ := extrema hp
    have bound := (mem_Icc.mp (sub (mem_image.mpr ⟨P.sup id,hm,rfl⟩))).2
    exact mem_biUnion.mpr ⟨P,hp,mem_image.mpr ⟨k,mem_Icc.mpr
      ⟨hk,(Nat.le_div_iff_mul_le mp).mpr bound⟩,rfl⟩⟩
  · intro hs
    obtain ⟨P,hp,mem⟩ := mem_biUnion.mp hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
    obtain ⟨kp,limit⟩ := mem_Icc.mp hk
    have positive (x : ℕ) (hx : x ∈ scale k P) : 0<x := by
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact Nat.mul_pos kp ((shape_data P hp).2.2.1 s hs)
    have nonempty : (scale k P).Nonempty := (shape_data P hp).2.1.image _
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,nonempty,
      (bad_classification nonempty positive).mpr ⟨P,hp,k,kp,rfl⟩⟩
    intro x hx
    refine mem_Icc.mpr ⟨positive _ hx,?_⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact (Nat.mul_le_mul_left k (le_sup (f:=id) hs)).trans
      ((Nat.le_div_iff_mul_le (extrema hp).2).mp limit)

private theorem sum_shapes (H : ℕ) : (failed H).card = ∑ P ∈ shapes,H/P.sup id := by
  classical
  rw [families,card_biUnion]
  · apply sum_congr rfl
    intro P hp
    have inj : Function.Injective (fun k => scale k P) := by
      intro k l eq
      have g := congrArg (fun S : Finset ℕ => S.gcd id) eq
      simpa only [gcd_scale,(shape_data P hp).1,Nat.mul_one] using g
    simp [family,card_image_of_injective _ inj,Nat.card_Icc]
  · intro P hp R hr ne
    apply disjoint_left.mpr
    intro S hP hR
    obtain ⟨k,kp,eq⟩ := mem_image.mp hP
    obtain ⟨l,lp,eq'⟩ := mem_image.mp hR
    have sh := congrArg unitShape (eq.trans eq'.symm)
    rw [shape_scale (mem_Icc.mp kp).1, shape_scale (mem_Icc.mp lp).1] at sh
    apply ne
    simpa [unitShape,(shape_data P hp).1,(shape_data R hr).1] using sh

private def maxima : List ℕ := [1,2,3,3,3,4,4,4,4,6,6,6,6,6,6,6,8,8,8,8,8,8,8,8,12,12,12,12,12,12,12,12,12,12,24,24,24,24,24,24,24,24,24,24,24,24]

private theorem distribution : shapes.val.map (fun P => P.sup id) = (maxima : Multiset ℕ) := by
  decide +kernel

theorem failure_count (H : ℕ) : (failed H).card =
    H + H/2 + 3*(H/3) + 4*(H/4) + 7*(H/6) + 8*(H/8) + 10*(H/12) + 12*(H/24) := by
  rw [sum_shapes]
  change (shapes.val.map (fun P => H/P.sup id)).sum = _
  rw [show shapes.val.map (fun P => H/P.sup id) =
      (shapes.val.map (fun P => P.sup id)).map (H/·) by rw [Multiset.map_map]; rfl, distribution]
  simp only [maxima, Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.div_one]
  omega

theorem failure_period (H : ℕ) : (failed (H+24)).card = (failed H).card + 168 := by
  rw [failure_count,failure_count]
  omega

theorem failure_multiples (H : ℕ) : (failed (24*H)).card = 168*H := by
  rw [failure_count]
  omega

#print axioms failure_count
#print axioms failure_period
#print axioms failure_multiples
end ParallelTriples.Menus
