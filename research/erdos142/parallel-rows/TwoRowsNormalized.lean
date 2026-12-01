import Mathlib

/-! Two parallel rows of k-1 equally spaced points on the integer line. -/
namespace ParallelRows
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def Row (k s b x : ℕ) : Prop := ∃ j < k-1, x = b+j*s
def Pair (k s d x : ℕ) : Prop := Row k s 0 x ∨ Row k s d x
def Run (k s d : ℕ) : Prop := ∃ a t : ℕ, 0 < t ∧ ∀ i < k, Pair k s d (a+i*t)

/-- Interval bounds on an occupied site when the row step is one. -/
private theorem unit_site {k d x : ℕ} (h : Pair k 1 d x) :
    x ≤ k-2 ∨ (d ≤ x ∧ x ≤ d+(k-2)) := by
  rcases h with ⟨j,hj,h⟩ | ⟨j,hj,h⟩ <;> omega

private theorem unit_gap {k d a t : ℕ} (hk : 3 ≤ k) (ht : 0 < t)
    (all : ∀ i < k, Pair k 1 d (a+i*t)) : d ≤ k-2+t := by
  by_contra! gap
  have delta : k-1 ≤ (k-1)*t := by
    simpa using Nat.mul_le_mul_left (k-1) (show 1 ≤ t by omega)
  have last := unit_site (all (k-1) (by omega))
  have start := unit_site (show Pair k 1 d a by simpa using all 0 (by omega))
  have hstart : a ≤ k-2 := by omega
  have stays (i : ℕ) (bound : i < k) : a+i*t ≤ k-2 := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have prev := ih (by omega)
      have next := unit_site (all (i+1) bound)
      rw [Nat.add_mul,one_mul] at next ⊢
      omega
  exact (by have := stays (k-1) (by omega); omega)

/-- On the unit lattice the largest forbidden integral shift is 2 floor(k/2). -/
theorem unit_iff {k d : ℕ} (hk : 3 ≤ k) (hd : 0 < d) :
    Run k 1 d ↔ d ≤ 2*(k/2) := by
  constructor
  · rintro ⟨a,t,ht,all⟩
    by_contra! big
    let m := k/2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have kk : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
    have gap := unit_gap hk ht all
    have last := unit_site (all (k-1) (by omega))
    have first := unit_site (show Pair k 1 d a by simpa using all 0 (by omega))
    have delta : k-1 ≤ (k-1)*t := by
      simpa using Nat.mul_le_mul_left (k-1) (show 1 ≤ t by omega)
    have hstart : a ≤ k-2 := by omega
    have hend : a+(k-1)*t ≤ d+(k-2) := by omega
    change 2*m < d at big
    rcases kk with even | odd
    · have hmany : 2 ≤ m := by omega
      have jump : 3 ≤ t := by omega
      have middle := unit_site (all (m-1) (by omega))
      have span := Nat.mul_le_mul_left (m-1) jump
      have span' := Nat.mul_le_mul_left m jump
      have sum : (k-1)*t=(m-1)*t+m*t := by rw [←Nat.add_mul]; congr 1; omega
      omega
    · have jump : 2 ≤ t := by omega
      have middle := unit_site (all m (by omega))
      have span := Nat.mul_le_mul_left m jump
      have sum : (k-1)*t=m*t+m*t := by rw [←Nat.add_mul]; congr 1; omega
      omega
  · intro small
    by_cases inner : d < k
    · refine ⟨0,1,by decide,?_⟩
      intro i hi
      simp only [zero_add,mul_one]
      by_cases last : i < k-1
      · exact Or.inl ⟨i,last,by simp⟩
      · exact Or.inr ⟨i-d,by omega,by omega⟩
    · have same : d=k := by omega
      refine ⟨0,2,by decide,?_⟩
      intro i hi
      simp only [zero_add]
      by_cases left : i < k/2
      · exact Or.inl ⟨2*i,by omega,by omega⟩
      · exact Or.inr ⟨2*i-d,by omega,by omega⟩

private theorem twin_span {k d x y : ℕ} (odd : d%2=1)
    (hx : Pair k 2 d x) (hy : Pair k 2 d y) (same : x%2=y%2) :
    y ≤ x+2*(k-2) := by
  rcases hx with ⟨i,hi,xi⟩ | ⟨i,hi,xi⟩ <;>
    rcases hy with ⟨j,hj,yj⟩ | ⟨j,hj,yj⟩ <;> omega

private theorem odd_floor {k d x : ℕ} (odd : d%2=1) (hx : Pair k 2 d x)
    (parity : x%2=1) : d ≤ x := by
  rcases hx with ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩ <;> omega

private theorem even_ceiling {k d x : ℕ} (odd : d%2=1) (hx : Pair k 2 d x)
    (parity : x%2=0) : x ≤ 2*(k-2) := by
  rcases hx with ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩ <;> omega

/-- On the doubled lattice an odd shift forces the witness step to be one. -/
theorem odd_step {k d a t : ℕ} (hk : 3 ≤ k) (odd : d%2=1) (ht : 0 < t)
    (all : ∀ i < k, Pair k 2 d (a+i*t)) : t=1 := by
  have first : Pair k 2 d a := by simpa using all 0 (by omega)
  let e := 2*((k-1)/2)
  have bounds : k-2 ≤ e ∧ e < k := by dsimp [e]; omega
  have twice : e*t=2*(((k-1)/2)*t) := by dsimp [e]; ring
  have par : a%2 = (a+e*t)%2 := by rw [twice]; omega
  have span := twin_span odd first (all e bounds.2) par
  have le : t ≤ 2 := by
    by_contra! much
    have lower := Nat.mul_le_mul_left e (show 3 ≤ t by omega)
    omega
  by_contra! diff
  have two : t=2 := by omega
  subst t
  have last := all (k-1) (by omega)
  have par' : a%2 = (a+(k-1)*2)%2 := by omega
  have := twin_span odd first last par'
  omega

theorem odd_iff {k d : ℕ} (hk : 3 ≤ k) (odd : d%2=1) :
    Run k 2 d ↔ d < 2*(k/2) := by
  constructor
  · rintro ⟨a,t,ht,all⟩
    obtain rfl := odd_step hk odd ht all
    simp only [mul_one] at all
    have x : Pair k 2 d a := by simpa using all 0 (by omega)
    have y := all 1 (by omega)
    have lower : d ≤ a+1 := by
      by_cases ha : a%2=1
      · have := odd_floor odd x ha; omega
      · exact odd_floor odd y (by omega)
    have u := all (k-2) (by omega)
    have v := all (k-1) (by omega)
    have upper : a+(k-2) ≤ 2*(k-2) := by
      by_cases ha : (a+(k-2))%2=0
      · exact even_ceiling odd u ha
      · have := even_ceiling odd v (by omega); omega
    omega
  · intro small
    refine ⟨d-1,1,by decide,?_⟩
    intro i hi
    simp only [mul_one]
    by_cases even : i%2=0
    · exact Or.inl ⟨d/2+i/2,by omega,by omega⟩
    · exact Or.inr ⟨i/2,by omega,by omega⟩

#print axioms unit_iff
#print axioms odd_iff
end ParallelRows
