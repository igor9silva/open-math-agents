import TwoRowsAllLengths

namespace ParallelRows
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def Site (u v s d x : ℕ) : Prop := Row (u+1) s 0 x ∨ Row (v+1) s d x
def Long (k u v s d : ℕ) : Prop :=
  ∃ x t : ℕ, 0 < t ∧ ∀ i < k, Site u v s d (x+i*t)

theorem padded {k u v s d x t : ℕ} (uSmall : u < k) (vSmall : v < k)
    (all : ∀ i < k, Site u v s d (x+i*t)) :
    ∀ i < k, Pair k s d (x+i*t) := by
  intro i hi
  rcases all i hi with ⟨j,hj,h⟩ | ⟨j,hj,h⟩
  · exact Or.inl ⟨j,by omega,h⟩
  · exact Or.inr ⟨j,by omega,h⟩

private theorem scale_site {u v s d x q : ℕ} (hq : 0 < q) :
    Site u v (q*s) (q*d) (q*x) ↔ Site u v s d x := by
  simpa only [Site,mul_zero] using or_congr
    (scale_row (k:=u+1) (s:=s) (b:=0) (x:=x) hq)
    (scale_row (k:=v+1) (s:=s) (b:=d) (x:=x) hq)

theorem scale_long {k u v s d q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    Long k u v (q*s) (q*d) ↔ Long k u v s d := by
  have divs (y : ℕ) (site : Site u v (q*s) (q*d) y) : q ∣ y := by
    rcases site with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩
    · exact ⟨j*s,by ring⟩
    · exact ⟨d+j*s,by ring⟩
  constructor
  · rintro ⟨a,t,ht,all⟩
    have da : q ∣ a := divs _ (by simpa using all 0 (by omega))
    have dat : q ∣ a+t := divs _ (by simpa using all 1 (by omega))
    obtain ⟨w,hw⟩ := (Nat.dvd_add_iff_right da).mpr dat
    obtain ⟨b,hb⟩ := da
    refine ⟨b,w,by by_contra! h; simp [show w=0 by omega,hw] at ht,?_⟩
    intro i hi
    apply (scale_site hq).mp
    convert all i hi using 1
    rw [hb,hw]
    ring
  · rintro ⟨a,t,ht,all⟩
    refine ⟨q*a,q*t,Nat.mul_pos hq ht,?_⟩
    intro i hi
    convert (scale_site hq).mpr (all i hi) using 1
    ring

private theorem plain {u v d x : ℕ} (h : Site u v 1 d x) :
    x < u ∨ (d ≤ x ∧ x < d+v) := by
  rcases h with ⟨j,hj,h⟩ | ⟨j,hj,h⟩ <;> omega

/-- Beyond the longer row, an integral shift either joins the intervals or leaves
exactly one hole between two equally long odd rows. -/
theorem integral_threshold {k u v d : ℕ} (hk : 3 ≤ k) (su : u < k) (sv : v < k)
    (hd : 0 < d) :
    Long k u v 1 d ↔
      (d ≤ u ∧ k ≤ d+v) ∨ (k%2=0 ∧ u=k-1 ∧ v=k-1 ∧ d=k) := by
  constructor
  · rintro ⟨a,t,ht,all⟩
    have first := plain (show Site u v 1 d a by simpa using all 0 (by omega))
    have last := plain (all (k-1) (by omega))
    have delta : k-1 ≤ (k-1)*t := by
      simpa using Nat.mul_le_mul_left (k-1) (show 1 ≤ t by omega)
    have early : a < u := by omega
    have late : d ≤ a+(k-1)*t ∧ a+(k-1)*t < d+v := by omega
    by_cases joined : d ≤ u
    · exact Or.inl ⟨joined,by omega⟩
    · right
      have jump : 2 ≤ t := by
        by_contra! short
        have one : t=1 := by omega
        have left (i : ℕ) (hi : i < k) : a+i*t < u := by
          induction i with
          | zero => simpa
          | succ i ih =>
            have prev := ih (by omega)
            have site := plain (all (i+1) hi)
            rw [Nat.add_mul,one_mul] at site ⊢
            omega
        have := left (k-1) (by omega)
        omega
      let m := k/2
      have splitK : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
      have lower := Nat.mul_le_mul_left m jump
      rcases splitK with even | odd
      · have middle := plain (all m (by omega))
        have prev := plain (all (m-1) (by omega))
        have span := Nat.mul_le_mul_left (m-1) jump
        have sum : (k-1)*t=(m-1)*t+m*t := by rw [←Nat.add_mul]; congr 1; omega
        have two : t=2 := by
          by_contra! ne
          have high := Nat.mul_le_mul_left (m-1) (show 3 ≤ t by omega)
          omega
        subst t
        exact ⟨by omega,by omega,by omega,by omega⟩
      · have middle := plain (all m (by omega))
        have sum : (k-1)*t=m*t+m*t := by rw [←Nat.add_mul]; congr 1; omega
        omega
  · rintro (⟨join,span⟩ | ⟨even,hu,hv,hgap⟩)
    · refine ⟨0,1,by decide,?_⟩
      intro i hi
      simp only [zero_add,mul_one]
      by_cases low : i < u
      · exact Or.inl ⟨i,by omega,by simp⟩
      · exact Or.inr ⟨i-d,by omega,by omega⟩
    · subst u
      subst v
      subst d
      refine ⟨0,2,by decide,?_⟩
      intro i hi
      simp only [zero_add]
      by_cases left : i < k/2
      · exact Or.inl ⟨2*i,by omega,by omega⟩
      · exact Or.inr ⟨2*i-k,by omega,by omega⟩

private theorem parity_site {u v d x : ℕ} (odd : d%2=1) (h : Site u v 2 d x) :
    (x%2=0 → x+2 ≤ 2*u) ∧ (x%2=1 → d ≤ x ∧ x+2 ≤ d+2*v) := by
  rcases h with ⟨j,hj,h⟩ | ⟨j,hj,h⟩ <;> omega

theorem half_threshold {k u v d : ℕ} (hk : 3 ≤ k) (su : u < k) (sv : v < k)
    (odd : d%2=1) :
    Long k u v 2 d ↔ d+k ≤ 2*u+1 ∧ k ≤ 2*v+1 := by
  constructor
  · rintro ⟨a,t,ht,all⟩
    obtain rfl := odd_step hk odd ht (padded su sv all)
    simp only [mul_one] at all
    have x := parity_site odd (show Site u v 2 d a by simpa using all 0 (by omega))
    have y := parity_site odd (all 1 (by omega))
    have e := parity_site odd (all (k-2) (by omega))
    have f := parity_site odd (all (k-1) (by omega))
    omega
  · rintro ⟨h0,h1⟩
    refine ⟨d-1,1,by decide,?_⟩
    intro i hi
    simp only [mul_one]
    by_cases even : i%2=0
    · exact Or.inl ⟨d/2+i/2,by omega,by omega⟩
    · exact Or.inr ⟨i/2,by omega,by omega⟩

#print axioms integral_threshold
#print axioms half_threshold
end ParallelRows
