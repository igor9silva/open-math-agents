import CustoDaGradeComUmPassoFaltante

/-! All minimum repairs of a one-exception grid are choices of one point
in the common intersection of the windows in each missing residue. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2900000

def missingGrid (b r : ℕ) := (range b).erase r
def centralChoices (p b t c : ℕ) := (Ico t (p*b)).filter (fun z => z%b=c)
abbrev GridChoice (p b t r : ℕ) := (c : missingGrid b r) → ↥(centralChoices p b t c.val)
def marksOf {p b t r : ℕ} (f : GridChoice p b t r) : Finset ℕ :=
  (univ : Finset (missingGrid b r)).image (fun c => (f c).val)
def gridRepairs (p b t r : ℕ) : Finset (Finset ℕ) :=
  (univ : Finset (GridChoice p b t r)).image marksOf

private theorem res {p b t r : ℕ} (f : GridChoice p b t r) (c : missingGrid b r) :
    (f c).val%b=c.val := (mem_filter.mp (f c).property).2

theorem marks_card {p b t r : ℕ} (hr : r<b) (f : GridChoice p b t r) :
    (marksOf f).card=b-1 := by
  have inj : Function.Injective (fun c => (f c).val) := by
    intro i j eq
    exact Subtype.ext ((res f i).symm.trans ((congrArg (·%b) eq).trans (res f j)))
  rw [marksOf,card_image_of_injective _ inj,card_univ,Fintype.card_coe,
    missingGrid,card_erase_of_mem (mem_range.mpr hr),card_range]

theorem marks_injective {p b t r : ℕ} : Function.Injective (@marksOf p b t r) := by
  intro f g eq
  funext c
  have mem : (f c).val∈marksOf g := eq ▸ mem_image_of_mem _ (mem_univ c)
  obtain ⟨i,_,same⟩:=mem_image.mp mem
  have indices : i=c:=Subtype.ext ((res g i).symm.trans ((congrArg (·%b) same).trans (res f c)))
  subst i
  exact Subtype.ext same.symm

theorem repairs_count (p b t r : ℕ) : (gridRepairs p b t r).card=
    ∏ c : missingGrid b r,(centralChoices p b t c.val).card := by
  simp only [gridRepairs,card_image_of_injective _ marks_injective,card_univ,
    GridChoice,Fintype.card_pi,Fintype.card_coe]

theorem grid_repairs_iff {p b t r : ℕ} (prime : b.Prime) (bp : b≤p) (one : p<2*b)
    (hr : r<b) (room : t+b≤p*b) (maxStep : p*b+t≤(p-1)*(p+1)) (J : Finset ℕ) :
    J∈gridRepairs p b t r ↔ J.card=b-1 ∧ HitsAll p (p*b+t) (grid b (p*b+t) r∪J) := by
  classical
  have hp:=prime.pos.trans_le bp
  have count : (missingGrid b r).card=b-1 := by
    simp only [missingGrid,card_erase_of_mem (mem_range.mpr hr),card_range]
  constructor
  · intro mem
    obtain ⟨f,_,rfl⟩:=mem_image.mp mem
    refine ⟨marks_card hr f,all_of_grid_step prime bp one hr maxStep _
      ((step_iff hp prime.pos (by omega) _).mpr (fun c hc => ?_))⟩
    by_cases same : c=r
    · have missing : c∉defects p b t (grid b (p*b+t) r) := by
        rw [grid_defects hp hr room,same];simp
      have good : Centered p b t (grid b (p*b+t) r) c ∨ Paired p b t (grid b (p*b+t) r) c := by
        by_contra bad;exact missing (mem_defects.mpr ⟨hc,bad⟩)
      exact lines_mono subset_union_left good
    · let i : missingGrid b r:=⟨c,mem_erase.mpr ⟨same,mem_range.mpr hc⟩⟩
      have here:=mem_filter.mp (f i).property
      have bounds:=mem_Ico.mp here.1
      exact Or.inl ⟨(f i).val,mem_union_right _ (mem_image_of_mem _ (mem_univ i)),
        here.2,bounds⟩
  · rintro ⟨sz,all_⟩
    have hit:=all_ b prime.pos
    have sub:=defects_project hp prime.pos (by omega : t≤p*b) hit
    rw [grid_defects hp hr room] at sub
    have large : (missingGrid b r).card≤(J.image (·%b)).card:=card_le_card sub
    have small : (J.image (·%b)).card≤J.card:=card_image_le
    have inj : Set.InjOn (·%b) (J:Set ℕ):=card_image_iff.mp (by omega)
    have pick (c : missingGrid b r) : ∃ z∈J,z∈centralChoices p b t c.val := by
      obtain ⟨ne,lt⟩:=mem_erase.mp c.property
      have new_ {x : ℕ} (hx : x∈grid b (p*b+t) r∪J) (xc : x%b=c.val) : x∈J := by
        rcases mem_union.mp hx with old|ok
        · exact False.elim (ne (xc.symm.trans (mem_filter.mp old).2))
        · exact ok
      rcases (step_iff hp prime.pos (by omega) _).mp hit c.val (mem_range.mp lt) with
        ⟨z,hz,zc,lo,hi⟩|⟨x,hx,y,hy,l,h,_,xr,yr,_⟩
      · exact ⟨z,new_ hz zc,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,zc⟩⟩
      · have eq:=inj (new_ hx xr) (new_ hy yr) (xr.trans yr.symm)
        omega
    choose z hz using pick
    let f : GridChoice p b t r:=fun c => ⟨z c,(hz c).2⟩
    have contained : marksOf f⊆J := by
      intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx;exact (hz i).1
    have same : marksOf f=J:=eq_of_subset_of_card_le contained (by rw [marks_card hr,sz])
    exact mem_image.mpr ⟨f,mem_univ _,same⟩

#print axioms grid_repairs_iff
#print axioms repairs_count
end Erdos142StepFringes
