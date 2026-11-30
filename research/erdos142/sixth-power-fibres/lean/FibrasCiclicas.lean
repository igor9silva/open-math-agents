import CopiasPeriodicas

/-! Arithmetic progressions in a cyclic group restricted to a safe residue
support. The modulus factors need not be coprime. -/
namespace CyclicDigitFibers
open Erdos142Periodic

/-- The quotient digit may be chosen independently at each allowed remainder. -/
def region (p : ℤ) (D : Set ℤ) (F : ℤ → Set ℤ) : Set ℤ :=
  {x | x % p ∈ D ∧ x / p ∈ F (x % p)}

theorem quotient_mod {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (z : ℤ) :
    (z % (p*q)) / p = (z/p) % q := by
  let r := z%p
  let s := (z/p)%q
  have hr0 : 0≤r := Int.emod_nonneg _ hp.ne'
  have hr1 : r<p := Int.emod_lt_of_pos _ hp
  have hs0 : 0≤s := Int.emod_nonneg _ hq.ne'
  have hs1 : s<q := Int.emod_lt_of_pos _ hq
  have eq : r+p*s+(p*q)*((z/p)/q)=z := by
    dsimp [r,s]
    linear_combination Int.emod_add_mul_ediv z p + p*Int.emod_add_mul_ediv (z/p) q
  have cap := mul_le_mul_of_nonneg_left (show s+1≤q by omega) hp.le
  have rem := ((Int.ediv_emod_unique (mul_pos hp hq)).2
    ⟨eq,add_nonneg hr0 (mul_nonneg hp.le hs0),by nlinarith⟩).2
  rw [rem, Int.add_mul_ediv_left _ _ hp.ne', Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]

private theorem normalize (a d j p : ℤ) :
    ((a%p)+j*(d%p))%p=(a+j*d)%p := by
  rw [Int.add_emod,Int.add_emod a]
  simp [Int.mul_emod]

private theorem digit_at {p q : ℤ} (hp : 0<p) (hq : 0<q)
    {r : ℤ} (hr0 : 0≤r) (hr1 : r<p) (v : ℤ) :
    ((r+p*v)%(p*q))%p=r ∧ ((r+p*v)%(p*q))/p=v%q := by
  rw [Int.emod_emod_of_dvd _ (dvd_mul_right p q),Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hr0 hr1,quotient_mod hp hq,Int.add_mul_ediv_left _ _ hp.ne',
    Int.ediv_eq_zero_of_lt hr0 hr1,zero_add]
  exact ⟨rfl,rfl⟩

/-- On a cyclically progression-free low support, a set in the product
modulus is safe exactly when its higher digits are safe in every used fibre. -/
theorem safe_iff {p q k : ℤ} (hp : 0<p) (hq : 0<q) (hk : 0<k)
    {D : Set ℤ} (low : CyclicFree k p D) (F : ℤ → Set ℤ) :
    CyclicFree k (p*q) (region p D F) ↔
      ∀ r, 0≤r → r<p → r∈D → CyclicFree k q (F r) := by
  constructor
  · intro whole r hr0 hr1 hr
    rintro ⟨a,d,ha0,ha1,hd0,hd1,run⟩
    apply whole
    have cap := mul_le_mul_of_nonneg_left (show a+1≤q by omega) hp.le
    refine ⟨r+p*a,p*d,add_nonneg hr0 (mul_nonneg hp.le ha0),by nlinarith,
      mul_pos hp hd0,mul_lt_mul_of_pos_left hd1 hp,?_⟩
    intro j hj hjk
    rw [show r+p*a+j*(p*d)=r+p*(a+j*d) by ring]
    obtain ⟨rem,quot⟩ := digit_at hp hq hr0 hr1 (a+j*d)
    exact ⟨rem.symm ▸ hr,by simpa only [rem,quot] using run j hj hjk⟩
  · intro higher
    rintro ⟨a,d,ha0,ha1,hd0,hd1,run⟩
    have lowerRun (j : ℤ) (hj : 0≤j) (hjk : j<k) : (a+j*d)%p∈D := by
      have h := (run j hj hjk).1
      rwa [Int.emod_emod_of_dvd _ (dvd_mul_right p q)] at h
    have dz : d%p=0 := by
      by_contra hn
      apply low
      refine ⟨a%p,d%p,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,
        lt_of_le_of_ne (Int.emod_nonneg _ hp.ne') (Ne.symm hn),Int.emod_lt_of_pos _ hp,?_⟩
      intro j hj hjk
      rw [normalize]
      exact lowerRun j hj hjk
    obtain ⟨e,hde⟩ := Int.dvd_of_emod_eq_zero dz
    have he0 : 0<e := by rw [hde] at hd0; exact (mul_pos_iff_of_pos_left hp).mp hd0
    have he1 : e<q := by rw [hde] at hd1; exact (mul_lt_mul_iff_right₀ hp).mp hd1
    let r := a%p
    have hr0 : 0≤r := Int.emod_nonneg _ hp.ne'
    have hr1 : r<p := Int.emod_lt_of_pos _ hp
    have hr : r∈D := by simpa [r] using lowerRun 0 le_rfl hk
    apply higher r hr0 hr1 hr
    have ha : a = r+p*(a/p) := (Int.emod_add_mul_ediv a p).symm
    have aq0 := Int.ediv_nonneg ha0 hp.le
    have aq1 : a/p<q := by
      by_contra! h
      have contra := mul_le_mul_of_nonneg_left h hp.le
      omega
    refine ⟨a/p,e,aq0,aq1,he0,he1,?_⟩
    intro j hj hjk
    have eq : a+j*d = r+p*(a/p+j*e) := by rw [hde]; linear_combination ha
    obtain ⟨rem,quot⟩ := digit_at hp hq hr0 hr1 (a/p+j*e)
    have h := (run j hj hjk).2
    simpa only [eq,rem,quot] using h

#print axioms safe_iff
end CyclicDigitFibers
