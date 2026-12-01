import RowMarks

namespace ParallelRows.Menus
open Finset
set_option maxHeartbeats 1500000

def dilate (a : ℕ) (S : Finset ℕ) := S.image (a*·)
def primitive (S : Finset ℕ) := S.image (fun s => s / S.gcd id)
def reciprocals (T : Finset ℕ) := T.image (T.lcm id / ·)
def shapes (T : Finset ℕ) := ((reciprocals T).powerset.erase ∅).image primitive

theorem gcd_dilate (a : ℕ) (S : Finset ℕ) : (dilate a S).gcd id = a*S.gcd id := by
  rw [dilate, gcd_image]
  change (S.gcd fun x => a*id x) = _
  rw [Finset.gcd_mul_left]
  simp

theorem primitive_dilate {a : ℕ} (ha : 0 < a) (S : Finset ℕ) :
    primitive (dilate a S) = primitive S := by
  unfold primitive
  rw [gcd_dilate]
  simp only [dilate, image_image]
  apply image_congr
  intro x _
  exact Nat.mul_div_mul_left _ _ ha

theorem recover (S : Finset ℕ) : dilate (S.gcd id) (primitive S) = S := by
  rw [dilate, primitive, image_image]
  convert (image_id (s:=S)) using 1
  apply image_congr
  intro x hx
  exact Nat.mul_div_cancel' (gcd_dvd (f:=id) hx)

theorem lcm_positive {T : Finset ℕ} (pos : ∀ t ∈ T, 0<t) : 0<T.lcm id :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun x hx => Nat.ne_of_gt (pos x hx)))

private theorem gcd_positive {S : Finset ℕ} (hne : S.Nonempty) (pos : ∀ s ∈ S, 0<s) :
    0<S.gcd id := by
  obtain ⟨s,hs⟩ := hne
  by_contra! h
  have zero := gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h) s hs
  have := pos s hs
  change s=0 at zero
  omega

theorem reciprocals_data {T : Finset ℕ} (pos : ∀ t ∈ T, 0<t) {u : ℕ} (hu : u ∈ reciprocals T) :
    0<u ∧ u ∣ T.lcm id ∧ ∃ t ∈ T, T.lcm id=u*t := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  have divides : t ∣ T.lcm id := Finset.dvd_lcm (f:=id) ht
  have prod := Nat.div_mul_cancel divides
  have hp := lcm_positive pos
  have positive := Nat.div_pos (Nat.le_of_dvd hp divides) (pos t ht)
  exact ⟨positive,Nat.div_dvd_of_dvd divides,t,ht,prod.symm⟩

private theorem scale_common {a : ℕ} {S T : Finset ℕ} (ha : 0<a) (ne : S.Nonempty) :
    Common T (dilate a S) ↔ Common T S := by
  constructor
  · rintro ⟨y,hy,all⟩
    obtain ⟨s,hs⟩ := ne
    obtain ⟨t,_,eq⟩ := all (a*s) (mem_image.mpr ⟨s,hs,rfl⟩)
    have dvd : a ∣ y := ⟨s*t,by rw [eq]; ring⟩
    obtain ⟨z,hz⟩ := dvd
    refine ⟨z,by by_contra! h; simp [show z=0 by omega,hz] at hy,?_⟩
    intro x hx
    obtain ⟨r,hr,ex⟩ := all (a*x) (mem_image.mpr ⟨x,hx,rfl⟩)
    exact ⟨r,hr,Nat.eq_of_mul_eq_mul_left ha (by rw [←hz,ex,Nat.mul_assoc])⟩
  · rintro ⟨y,hy,all⟩
    refine ⟨a*y,Nat.mul_pos ha hy,?_⟩
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := all s hs
    exact ⟨t,ht,by ring⟩

theorem shape_data {T P : Finset ℕ} (pos : ∀ t ∈ T, 0<t) (hp : P ∈ shapes T) :
    P.gcd id=1 ∧ P.Nonempty ∧ (∀ s ∈ P, 0<s ∧ s ∣ T.lcm id) ∧ Common T P := by
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨ne,sub⟩ := mem_erase.mp hw
  have existsW := nonempty_iff_ne_empty.mpr ne
  have data {w : ℕ} (hw : w∈W) := reciprocals_data pos (mem_powerset.mp sub hw)
  have gpos := gcd_positive existsW (fun w hw => (data hw).1)
  have pne : (primitive W).Nonempty := existsW.image _
  have g := congrArg (fun S : Finset ℕ => S.gcd id) (recover W)
  rw [gcd_dilate] at g
  have gone : (primitive W).gcd id=1 := Nat.eq_of_mul_eq_mul_left gpos (by simpa using g)
  refine ⟨gone,pne,?_,(scale_common gpos pne).mp ?_⟩
  · intro s hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    have d : W.gcd id ∣ w := gcd_dvd (f:=id) hw
    have positive := Nat.div_pos (Nat.le_of_dvd (data hw).1 d) gpos
    exact ⟨positive,(Nat.div_dvd_of_dvd d).trans (data hw).2.1⟩
  · rw [recover]
    exact ⟨T.lcm id,lcm_positive pos,fun w hw => (data hw).2.2⟩

theorem common_iff_shapes {T S : Finset ℕ} (tp : ∀ t ∈ T, 0<t) (ne : S.Nonempty)
    (sp : ∀ s ∈ S, 0<s) :
    Common T S ↔ ∃ P ∈ shapes T, ∃ a : ℕ, 0<a ∧ dilate a P = S := by
  classical
  constructor
  · rintro ⟨y,hy,all⟩
    let L := T.lcm id
    have step {s : ℕ} (hs : s∈S) : ∃ u ∈ reciprocals T, L*s=y*u := by
      obtain ⟨t,ht,eq⟩ := all s hs
      have prod : (L/t)*t=L := Nat.div_mul_cancel (Finset.dvd_lcm (f:=id) ht)
      refine ⟨L/t,mem_image.mpr ⟨t,ht,rfl⟩,?_⟩
      calc L*s = ((L/t)*t)*s := congrArg (·*s) prod.symm
        _ = y*(L/t) := by rw [eq]; ring
    let W := (reciprocals T).filter fun u => ∃ s ∈ S, L*s=y*u
    have match_sets : dilate L S = dilate y W := by
      ext z
      constructor
      · intro hz
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
        obtain ⟨u,hu,eq⟩ := step hs
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,s,hs,eq⟩,eq.symm⟩
      · intro hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        obtain ⟨s,hs,eq⟩ := (mem_filter.mp hu).2
        exact mem_image.mpr ⟨s,hs,eq⟩
    obtain ⟨s,hs⟩ := ne
    obtain ⟨u,hu,eq⟩ := step hs
    have nw : W.Nonempty := ⟨u,mem_filter.mpr ⟨hu,s,hs,eq⟩⟩
    have same := congrArg primitive match_sets
    rw [primitive_dilate (lcm_positive tp),primitive_dilate hy] at same
    have found : primitive S ∈ shapes T := same ▸ mem_image.mpr
      ⟨W,mem_erase.mpr ⟨nw.ne_empty,mem_powerset.mpr (filter_subset _ _)⟩,rfl⟩
    exact ⟨_,found,_,gcd_positive ⟨s,hs⟩ sp,recover S⟩
  · rintro ⟨P,hP,a,ha,rfl⟩
    have data := shape_data tp hP
    exact (scale_common ha data.2.1).mpr data.2.2.2

#print axioms common_iff_shapes
end ParallelRows.Menus
