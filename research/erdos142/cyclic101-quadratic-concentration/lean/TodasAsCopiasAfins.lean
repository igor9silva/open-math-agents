import TodasAsTrintaComQuinze
import GeometriaDasQuartasPotencias

/-! Full affine orbit and unique high-occupancy template of the quartic extremizer. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves Erdos142Reduction
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 3800000
set_option maxRecDepth 75000

theorem affine_family_mem {A : Finset K} : A∈affineThirties ↔
    ∃ u v : K,u≠0 ∧ moved denseExample u v=A := by
  constructor
  · intro mem
    obtain ⟨⟨u,v⟩,domain,eq⟩:=mem_image.mp mem
    exact ⟨u,v,by simpa using domain,eq⟩
  · rintro ⟨u,v,nz,eq⟩
    exact mem_image.mpr ⟨(u,v),by simpa using nz,eq⟩

theorem dense_size : denseExample.card=30 ∧ (quarter∩denseExample).card=15 := by
  simpa [dilate] using rotated_sizes (0 : Fin 25)

theorem affine_classification (A : Finset K) : A∈affineThirties ↔
    Free A ∧ 30≤A.card ∧ ∃ u v : K,u≠0 ∧ 15≤(moved quarter u v∩A).card := by
  constructor
  · intro mem
    obtain ⟨u,v,nz,rfl⟩:=affine_family_mem.mp mem
    exact ⟨moved_free example_free _ _ nz,by rw [moved_size _ _ _ nz,dense_size.1],
      u,v,nz,by rw [moved_inter _ _ _ _ nz,dense_size.2]⟩
  · rintro ⟨safe,large,u,v,nz,heavy⟩
    rw [overlap_pull _ _ _ _ nz] at heavy
    have size : (pull A u v nz).card=A.card := card_map _
    have h:=all_thirties (free_pull A safe u v nz) (by omega) heavy
    obtain ⟨i,_,form⟩:=mem_image.mp h
    let r : K := 16^i
    have transform : moved denseExample r 0=pull A u v nz := by
      simpa [moved,Erdos142Moments.image,dilate,r] using form
    apply affine_family_mem.mpr
    refine ⟨u*r,v,mul_ne_zero nz (pow_ne_zero _ (by decide)),?_⟩
    calc
      moved denseExample (u*r) v=moved (moved denseExample r 0) u v := by rw [moved_comp];simp
      _=moved (pull A u v nz) u v := by rw [transform]
      _=A := moved_from_pull _ _ _ nz

theorem ten_thousand_one_hundred : ∃ F : Finset (Finset K),F.card=10100 ∧
    ∀ A : Finset K,A∈F ↔ Free A ∧ 30≤A.card ∧
      ∃ u v : K,u≠0 ∧ 15≤(moved quarter u v∩A).card :=
  ⟨affineThirties,affine_count,affine_classification⟩

#print axioms ten_thousand_one_hundred
end Erdos142QuarterAtlas
