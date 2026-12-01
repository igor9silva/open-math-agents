import TwoRowsAllLengths

namespace ParallelRows.Menus
open Finset
set_option maxHeartbeats 1000000

def factors (m : ℕ) : Finset ℕ :=
  (Icc 1 (2*m)) ∪ (Icc 1 (2*m)).image (2*·)

def Common (T S : Finset ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ ∀ s ∈ S, ∃ t ∈ T, y=s*t

def Blocked (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ s ∈ S, Run k s d

private theorem factor_cases {m t : ℕ} (ht : t ∈ factors m) :
    (∃ j, 0 < j ∧ j ≤ 2*m ∧ t=2*j) ∨ ∃ j < m, t=2*j+1 := by
  rcases mem_union.mp ht with small | twice
  · obtain ⟨low,high⟩ := mem_Icc.mp small
    by_cases even : t%2=0
    · exact Or.inl ⟨t/2,by omega,by omega,by omega⟩
    · exact Or.inr ⟨t/2,by omega,by omega⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp twice
    exact Or.inl ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,rfl⟩

theorem factors_positive {m t : ℕ} (ht : t ∈ factors m) : 0 < t := by
  rcases factor_cases ht with ⟨j,_,_,rfl⟩ | ⟨j,_,rfl⟩ <;> omega

theorem one_factor {m : ℕ} (hm : 0 < m) : 1 ∈ factors m :=
  mem_union_left _ (mem_Icc.mpr ⟨by decide,by omega⟩)

theorem blocked_iff_common {k : ℕ} {S : Finset ℕ} (hk : 3 ≤ k)
    (pos : ∀ s ∈ S, 0<s) : Blocked k S ↔ Common (factors (k/2)) S := by
  constructor
  · rintro ⟨d,hd,all⟩
    refine ⟨2*d,by omega,fun s hs => ?_⟩
    rcases (run_iff hk (pos s hs) hd).mp (all s hs) with ⟨j,hj,bound,eq⟩ | ⟨j,bound,eq⟩
    · exact ⟨2*j,mem_union_right _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,bound⟩,rfl⟩),by rw [eq]; ring⟩
    · exact ⟨2*j+1,mem_union_left _ (mem_Icc.mpr ⟨by omega,by omega⟩),eq⟩
  · rintro ⟨y,hy,all⟩
    by_cases even : y%2=0
    · have eq : 2*(y/2)=y := by omega
      refine ⟨y/2,by omega,fun s hs => (run_iff hk (pos s hs) (by omega)).mpr ?_⟩
      obtain ⟨t,ht,hy⟩ := all s hs
      rcases factor_cases ht with ⟨j,hj,bound,rfl⟩ | ⟨j,bound,rfl⟩
      · refine Or.inl ⟨j,hj,bound,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ?_⟩
        calc 2*(y/2) = s*(2*j) := eq.trans hy
          _ = 2*(s*j) := by ring
      · exact Or.inr ⟨j,bound,eq.trans hy⟩
    · refine ⟨y,hy,fun s hs => (run_iff hk (pos s hs) hy).mpr ?_⟩
      obtain ⟨t,ht,hy⟩ := all s hs
      rcases factor_cases ht with ⟨j,hj,bound,rfl⟩ | ⟨j,bound,rfl⟩
      · have : y=2*(s*j) := by rw [hy]; ring
        omega
      · exact Or.inl ⟨2*j+1,by omega,by omega,hy⟩

theorem factors_lcm {m : ℕ} (hm : 0 < m) : (factors m).lcm id = 2*(Icc 1 (2*m)).lcm id := by
  let I := Icc 1 (2*m)
  let L := (factors m).lcm id
  have twice {t : ℕ} (ht : t ∈ I) : 2*t ∣ L :=
    Finset.dvd_lcm (f:=id) (mem_union_right _ (mem_image.mpr ⟨t,ht,rfl⟩) : 2*t ∈ factors m)
  have one : 1 ∈ I := mem_Icc.mpr ⟨by decide,by omega⟩
  have two : 2 ∣ L := by simpa using twice one
  obtain ⟨e,he⟩ := two
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro t ht
    rcases mem_union.mp ht with low | high
    · exact (Finset.dvd_lcm (f:=id) low).trans (dvd_mul_left _ _)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp high
      exact Nat.mul_dvd_mul_left 2 (Finset.dvd_lcm (f:=id) hj)
  · change 2*I.lcm id ∣ L
    rw [he]
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro t ht
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
    rw [←he]
    exact twice ht

#print axioms blocked_iff_common
#print axioms factors_lcm
end ParallelRows.Menus
