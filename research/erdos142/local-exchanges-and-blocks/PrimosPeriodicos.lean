import CopiasPeriodicas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int

/-!
# The shortest periodic test for a fixed prime modulus

Below p−1, uniqueness of the direction of an interval progression forces the
half-length threshold at each prime. At k=p−1 the direction need not be unique.
-/
namespace Erdos142Prime
open Erdos142Periodic

private theorem rem_step (a d j q : ℤ) :
    (a%q+j*(d%q))%q=(a+j*d)%q := by
  rw [Int.add_emod,Int.add_emod a];simp [Int.mul_emod]

private theorem next_rem (a d j q : ℤ) :
    (a+(j+1)*d)%q=((a+j*d)%q+d%q)%q := by
  rw [← Int.add_emod];congr 1;ring

theorem onto_interval {k : ℤ} {f : ℤ → ℤ}
    (into : Set.MapsTo f (Set.Ico 0 k) (Set.Ico 0 k))
    (inj : Set.InjOn f (Set.Ico 0 k)) : Set.SurjOn f (Set.Ico 0 k) (Set.Ico 0 k) := by
  let I := Finset.Ico (0:ℤ) k
  have setEq : (↑I : Set ℤ) = Set.Ico 0 k := Finset.coe_Ico _ _
  rw [← setEq] at into inj ⊢
  exact Finset.surjOn_of_injOn_of_card_le f into inj le_rfl

/-- A modular k-progression of *distinct* terms inside [0,k) covers that
interval. When 2 ≤ k ≤ p−2 it traverses it in one of its two natural orders. -/
theorem interval_run_rigid {k p a d : ℤ} (hk : 2≤k) (gap : k+2≤p)
    (into : Set.MapsTo (fun j : ℤ => (a+j*d)%p) (Set.Ico 0 k) (Set.Ico 0 k))
    (inj : Set.InjOn (fun j : ℤ => (a+j*d)%p) (Set.Ico 0 k))
    (nonzero : d%p≠0) :
    (d%p=1 ∧ a%p=0) ∨ (d%p=p-1 ∧ a%p=k-1) := by
  have hp : 0<p := by omega
  let e := d%p
  have el : 0<e := lt_of_le_of_ne (Int.emod_nonneg _ hp.ne') (Ne.symm nonzero)
  have eu : e<p := Int.emod_lt_of_pos _ hp
  have onto := onto_interval into inj
  have first := into (show (0:ℤ) ∈ Set.Ico 0 k from ⟨le_rfl,by omega⟩)
  simp only [zero_mul,add_zero] at first
  obtain ⟨fl,fu⟩ := first
  change 0≤a%p at fl
  change a%p<k at fu
  have directions : e=1 ∨ e=p-1 := by
    by_contra! bad
    let u := max 0 (k-e)
    have ul : 0≤u := le_max_left _ _
    have uk : u≤k-2 := max_le (by omega) (by omega)
    have lo : k≤u+e := by have := le_max_right 0 (k-e);dsimp [u];omega
    have hi : u+e≤p-2 := by
      dsimp [u];rcases le_total 0 (k-e) with h|h
      · rw [max_eq_right h];omega
      · rw [max_eq_left h];omega
    have leak (x : ℤ) (xl : u≤x) (xu : x≤u+1) : (a+(k-1)*d)%p=x := by
      obtain ⟨j,hj,same⟩ := onto (show x∈Set.Ico 0 k from ⟨by omega,by omega⟩)
      obtain ⟨jl,ju⟩ := hj
      change (a+j*d)%p=x at same
      by_cases last : j=k-1
      · rwa [last] at same
      have next := (into (show j+1∈Set.Ico 0 k from ⟨by omega,by omega⟩)).2
      change (a+(j+1)*d)%p<k at next
      rw [next_rem,same] at next
      change (x+e)%p<k at next
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at next
      omega
    have left := leak u le_rfl (by omega)
    have right := leak (u+1) (by omega) le_rfl
    omega
  rcases directions with pos|neg
  · left;refine ⟨pos,?_⟩
    by_contra z
    let j := k-a%p
    have h := (into (show j∈Set.Ico 0 k from ⟨by dsimp [j];omega,by dsimp [j];omega⟩)).2
    change (a+j*d)%p<k at h
    rw [← rem_step a d j p] at h
    change (a%p+j*e)%p<k at h
    rw [pos,mul_one,show a%p+j=k by dsimp [j];omega,Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  · right;refine ⟨neg,?_⟩
    by_contra z
    let j := a%p+1
    have h := (into (show j∈Set.Ico 0 k from ⟨by dsimp [j];omega,by dsimp [j];omega⟩)).2
    change (a+j*d)%p<k at h
    rw [← rem_step a d j p] at h
    change (a%p+j*e)%p<k at h
    have id : a%p+j*(p-1)=(p-1)+p*(j-1) := by dsimp [j];ring
    rw [neg,id,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

theorem small_dvd {x p : ℤ} (_hp : 0<p) (lo : -p<x) (hi : x<p) (hd : p ∣ x) :
    x=0 := by
  rcases lt_trichotomy x 0 with neg|zero|pos
  · have divneg : p ∣ -x := by
      obtain ⟨v,hv⟩ := hd
      exact ⟨-v,by rw [hv,mul_neg]⟩
    have h := Int.le_of_dvd (show 0 < -x by omega) divneg
    omega
  · exact zero
  · have := Int.le_of_dvd pos hd;omega

private theorem inject_run {p a d k : ℤ} (prime : Prime p) (hp : 0<p) (kcap : k≤p)
    (nz : ¬p ∣ d) : Set.InjOn (fun j : ℤ => (a+j*d)%p) (Set.Ico 0 k) := by
  intro i hi j hj eq
  obtain ⟨il,iu⟩ := hi
  obtain ⟨jl,ju⟩ := hj
  have congr : Int.ModEq p (a+i*d) (a+j*d) := eq
  have dv := Int.modEq_iff_dvd.mp congr
  rw [show a+j*d-(a+i*d)=(j-i)*d by ring] at dv
  have short := small_dvd hp (by omega : -p<j-i) (by omega : j-i<p)
    ((prime.dvd_or_dvd dv).resolve_right nz)
  omega

/-- The test height h is exact for a fixed modulus if this equivalence holds
for all choices of digits in that modulus. -/
def Test (k p h : ℤ) : Prop :=
  ∀ D : Set ℤ, RunFree k (Copies p h D) ↔ CyclicFree k p D

private theorem step_lt {k p h a d : ℤ} {D : Set ℤ} (hk : 2≤k) (hp : 0<p)
    (proper : h<k) (run : ∀ j : ℤ, 0≤j → j<k → a+j*d ∈ Copies p h D) : d<p := by
  have lo := (run 0 (by omega) (by omega)).1
  simp only [zero_mul, add_zero] at lo
  have hi := (run (k-1) (by omega) (by omega)).2.1
  by_contra! large
  have big := mul_le_mul_of_nonneg_left large (show 0≤k-1 by omega)
  have width := mul_le_mul_of_nonneg_right (show h≤k-1 by omega) hp.le
  omega

theorem no_vertical_test {k p h : ℤ} (hk : 2≤k) (hp : 2≤p) (many : k≤h) :
    ¬Test k p h := by
  intro all
  have cyclic : CyclicFree k p {0} := by
    rintro ⟨a,d,al,au,dl,du,run⟩
    have z := run 0 (by omega) (by omega)
    have o := run 1 (by omega) (by omega)
    simp only [Set.mem_singleton_iff,zero_mul,add_zero,one_mul,Int.emod_eq_of_lt al au] at z o
    rw [z,zero_add,Int.emod_eq_of_lt dl.le du] at o;omega
  apply (all {0}).2 cyclic
  refine ⟨0,p,by omega,?_⟩
  intro j hj he
  change 0≤0+j*p ∧ 0+j*p<h*p ∧ (0+j*p)%p∈({0}:Set ℤ)
  exact ⟨by nlinarith [mul_nonneg hj (show 0≤p by omega)],
    by simpa using mul_lt_mul_of_pos_right (show j<h by omega) (show 0<p by omega),by simp⟩

/-- Digits that double into the initial interval [0,k). -/
def doubledDigits (k p : ℤ) : Set ℤ := {x | (2*x)%p<k}

private theorem remainder_le {x p : ℤ} (hx : 0≤x) (hp : 0<p) : x%p≤x := by
  have total := Int.emod_add_mul_ediv x p
  have prod := mul_nonneg hp.le (Int.ediv_nonneg hx hp.le)
  omega

private theorem double_rem (x p : ℤ) : (2*(x%p))%p=(2*x)%p := by simp [Int.mul_emod]

/-- Pulling an interval back under doubling gives a sharp counterexample if every
modular run it contains is injective after doubling. -/
theorem doubled_free {p k h : ℤ} (hk : 2≤k) (cap : k+2≤p) (few : 2*h<k)
    (rigid : ∀ a d : ℤ, 0<d → d<p →
      Set.MapsTo (fun j : ℤ => (2*a+j*(2*d))%p) (Set.Ico 0 k) (Set.Ico 0 k) →
      (2*d)%p≠0 ∧ Set.InjOn (fun j : ℤ => (2*a+j*(2*d))%p) (Set.Ico 0 k)) :
    RunFree k (Copies p h (doubledDigits k p)) := by
  have hp : 0<p := by omega
  rintro ⟨a,d,hd,run⟩
  have du := step_lt hk hp (by omega) run
  have into : Set.MapsTo (fun j : ℤ => (2*a+j*(2*d))%p) (Set.Ico 0 k) (Set.Ico 0 k) := by
    rintro j ⟨hj,he⟩
    have x := (run j hj he).2.2
    change (2*((a+j*d)%p))%p<k at x
    rw [double_rem,show 2*(a+j*d)=2*a+j*(2*d) by ring] at x
    exact ⟨Int.emod_nonneg _ hp.ne',x⟩
  obtain ⟨nz,inj⟩ := rigid a d hd du into
  have rig := interval_run_rigid hk cap into inj nz
  have first := (run 0 (by omega) (by omega)).1
  simp only [zero_mul,add_zero] at first
  have last := (run (k-1) (by omega) (by omega)).2.1
  have width := mul_le_mul_of_nonneg_right (show 2*h≤k-1 by omega) hp.le
  rcases rig with ⟨pos,_⟩ | ⟨neg,start⟩
  · have large : p≤2*d := by
      by_contra! short
      rw [Int.emod_eq_of_lt (by omega) short] at pos;omega
    have bound := mul_le_mul_of_nonneg_left large (show 0≤k-1 by omega)
    nlinarith only [bound,first,last,width]
  · have dd := remainder_le (x:=2*d) (by omega) hp
    have aa := remainder_le (x:=2*a) (by omega) hp
    rw [neg] at dd
    rw [start] at aa
    have bound := mul_le_mul_of_nonneg_left dd (show 0≤k-1 by omega)
    nlinarith only [bound,aa,last,width]

theorem doubled_cycle {k b : ℤ} (hk : 2≤k) (cap : k≤2*b+1) :
    ¬CyclicFree k (2*b+1) (doubledDigits k (2*b+1)) := by
  let p := 2*b+1
  have hp : k≤p := cap
  intro no
  apply no
  refine ⟨0,b+1,by omega,by omega,by omega,by omega,?_⟩
  intro j hj he
  change (2*((0+j*(b+1))%p))%p<k
  rw [zero_add,double_rem,show 2*(j*(b+1))=j+p*j by dsimp [p];ring,
    Int.add_mul_emod_self_left,Int.emod_eq_of_lt hj (by omega)]
  exact he

/-- For each odd prime p ≥ k+2 the planted modular k-set has no integer
k-progression in h copies whenever 2h < k. -/
theorem prime_distinct_obstruction {k b h : ℤ} (hk : 2≤k) (room : k+2≤2*b+1)
    (prime : Prime (2*b+1)) (few : 2*h<k) :
    RunFree k (Copies (2*b+1) h (doubledDigits k (2*b+1))) ∧
      ¬CyclicFree k (2*b+1) (doubledDigits k (2*b+1)) := by
  let p := 2*b+1
  have hp : 0<p := by dsimp [p];omega
  have cap : k+2≤p := room
  refine ⟨doubled_free hk cap few ?_,doubled_cycle hk (by omega)⟩
  intro a d hd du _
  have nn : ¬p ∣ d := fun yes => (not_le_of_gt du) (Int.le_of_dvd hd yes)
  have nt : ¬p ∣ 2 := fun yes => (by have := Int.le_of_dvd (by decide : (0:ℤ)<2) yes;omega)
  have nd : ¬p ∣ 2*d := fun yes => ((prime.dvd_or_dvd yes).elim nt nn)
  exact ⟨fun hz => nd (Int.dvd_of_emod_eq_zero hz),inject_run prime hp (by omega) nd⟩

theorem exact_below_prime {k b h : ℤ} (hk : 2≤k) (hh : 0<h) (room : k+2≤2*b+1)
    (prime : Prime (2*b+1)) : Test k (2*b+1) h ↔ h<k ∧ k≤2*h := by
  constructor
  · intro test
    constructor
    · by_contra! many
      exact no_vertical_test hk (by omega) many test
    · by_contra! few
      obtain ⟨free,cyclic⟩ := prime_distinct_obstruction hk room prime few
      exact cyclic ((test _).1 free)
  · rintro ⟨proper,enough⟩ D
    exact copies_test (by omega) hh proper enough D

theorem short_of_cyclic {k p h : ℤ} (hk : 2≤k) (hp : 0<p) (proper : h<k)
    {D : Set ℤ} (cyclic : CyclicFree k p D) : RunFree k (Copies p h D) := by
  have full := (copies_test (h:=k-1) hp (by omega) (by omega) (by omega) D).2 cyclic
  rintro ⟨a,d,hd,run⟩
  apply full
  refine ⟨a,d,hd,?_⟩
  intro j hj he
  obtain ⟨lo,hi,mem⟩ := run j hj he
  have width := mul_le_mul_of_nonneg_right (show h≤k-1 by omega) hp.le
  exact ⟨lo,by omega,mem⟩

theorem full_orbit {p a d : ℤ} (prime : Prime p) (hp : 0<p) (hd : 0<d) (du : d<p) :
    Set.SurjOn (fun j : ℤ => (a+j*d)%p) (Set.Ico 0 p) (Set.Ico 0 p) := by
  apply onto_interval
  · intro j _
    exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  · exact inject_run prime hp le_rfl (fun div => (not_le_of_gt du) (Int.le_of_dvd hd div))

/-- For k≥p the cyclic progression visits every residue. Thus the only
obstructed mask is the full period, and h p ≥ k is the exact lower test. -/
theorem exact_at_or_above_prime {p k h : ℤ} (prime : Prime p) (hp : 2≤p) (beyond : p≤k) :
    Test k p h ↔ h<k ∧ k≤h*p := by
  have hk : 2≤k := by omega
  have pos : 0<p := by omega
  constructor
  · intro test
    constructor
    · by_contra! large
      exact no_vertical_test hk hp large test
    · by_contra! short
      have free : RunFree k (Copies p h Set.univ) := by
        rintro ⟨a,d,hd,run⟩
        have first := (run 0 (by omega) (by omega)).1
        have last := (run (k-1) (by omega) (by omega)).2.1
        simp only [zero_mul,add_zero] at first
        have span := mul_le_mul_of_nonneg_left (show 1≤d by omega) (show 0≤k-1 by omega)
        simp only [mul_one] at span;omega
      exact ((test _).1 free) ⟨0,1,by omega,by omega,by omega,by omega,
        fun _ _ _ => Set.mem_univ _⟩
  · rintro ⟨proper,space⟩ D
    refine ⟨?_,short_of_cyclic hk pos proper⟩
    intro plain
    rintro ⟨a,d,_,_,hd,du,run⟩
    apply plain
    refine ⟨0,1,by decide,?_⟩
    intro j hj he
    obtain ⟨z,hz,eq⟩ := full_orbit (a:=a) prime pos hd du
      (show j%p ∈ Set.Ico 0 p from ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩)
    change (a+z*d)%p=j%p at eq
    change 0≤0+j*1 ∧ 0+j*1<h*p ∧ (0+j*1)%p∈D
    simp only [mul_one,zero_add]
    exact ⟨hj,by omega,eq ▸ run z hz.1 (lt_of_lt_of_le hz.2 beyond)⟩

/-- With k=p−1, p≥5, a cyclic obstruction uses at least p−1 residues.
Two periods contain the p−1 consecutive sites between copies of the
potential missing digit. One period can miss them. -/
theorem exact_one_below_prime {p h : ℤ} (prime : Prime p) (hp : 5≤p) (hh : 0<h) :
    Test (p-1) p h ↔ h<p-1 ∧ 2≤h := by
  have pos : 0<p := by omega
  constructor
  · intro test
    constructor
    · by_contra! large
      exact no_vertical_test (by omega) (by omega) large test
    · by_contra! small
      have one : h=1 := by omega
      subst h
      let D : Set ℤ := {x | x≠1}
      have free : RunFree (p-1) (Copies p 1 D) := by
        rintro ⟨a,d,hd,run⟩
        have first := (run 0 (by omega) (by omega)).1
        have last := (run (p-1-1) (by omega) (by omega)).2.1
        simp only [zero_mul,add_zero] at first
        simp only [one_mul] at last
        have step : d=1 := by
          by_contra ne
          have span := mul_le_mul_of_nonneg_left (show 2≤d by omega) (show 0≤p-1-1 by omega)
          omega
        subst d
        simp only [mul_one] at last
        have bad := (run (1-a) (by omega) (by omega)).2.2
        change (a+(1-a)*1)%p≠1 at bad
        rw [show a+(1-a)*1=1 by ring,Int.emod_eq_of_lt (by omega) (by omega)] at bad
        exact bad rfl
      apply ((test D).1 free)
      refine ⟨2,1,by omega,by omega,by decide,by omega,?_⟩
      intro j hj he
      change (2+j*1)%p≠1
      rw [mul_one]
      by_cases lt : 2+j<p
      · rw [Int.emod_eq_of_lt (by omega) lt];omega
      · rw [show 2+j=p by omega,Int.emod_self];decide
  · rintro ⟨proper,two⟩ D
    refine ⟨?_,short_of_cyclic (by omega) pos proper⟩
    intro plain
    rintro ⟨a,d,_,_,hd,du,run⟩
    let z := (a+(p-1)*d)%p
    have zl : 0≤z := Int.emod_nonneg _ pos.ne'
    have zu : z<p := Int.emod_lt_of_pos _ pos
    have rest (x : ℤ) (xl : 0≤x) (xu : x<p) (other : x≠z) : x∈D := by
      obtain ⟨j,hj,eq⟩ := full_orbit (a:=a) prime pos hd du (show x∈Set.Ico 0 p from ⟨xl,xu⟩)
      change (a+j*d)%p=x at eq
      have last : j≠p-1 := by rintro rfl;exact other eq.symm
      exact eq ▸ run j hj.1 (by have := hj.2;omega)
    apply plain
    refine ⟨z+1,1,by decide,?_⟩
    intro j hj he
    let x := z+1+j
    have cap := mul_le_mul_of_nonneg_right two pos.le
    change 0≤z+1+j*1 ∧ z+1+j*1<h*p ∧ (z+1+j*1)%p∈D
    simp only [mul_one]
    refine ⟨by omega,by omega,rest _ (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos) ?_⟩
    intro same
    have congr : Int.ModEq p (z+1+j) z := by
      change (z+1+j)%p=z%p
      rwa [Int.emod_eq_of_lt zl zu]
    have dd := Int.modEq_iff_dvd.mp congr
    have zero := small_dvd pos (by omega : -p < z-(z+1+j)) (by omega : z-(z+1+j)<p) dd
    omega

/-- Complete fixed-prime classification. The displayed inequalities avoid
division and cover the small primes 2 and 3. -/
theorem prime_test_iff (p : ℕ) (prime : p.Prime) {k h : ℤ} (hk : 2≤k) (hh : 0<h) :
    Test k (p:ℤ) h ↔ h<k ∧
      (if (p:ℤ)≤k then k≤h*(p:ℤ) else if k+1=(p:ℤ) ∧ 2<k then 2≤h else k≤2*h) := by
  have hp : (2:ℤ)≤p := by exact_mod_cast prime.two_le
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp prime
  by_cases beyond : (p:ℤ)≤k
  · rw [if_pos beyond]
    exact exact_at_or_above_prime pr hp beyond
  rw [if_neg beyond]
  by_cases bound : k+1=(p:ℤ) ∧ 2<k
  · rw [if_pos bound]
    have k_eq : k=(p:ℤ)-1 := by omega
    have p5 : 5≤(p:ℤ) := by
      obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
      omega
    rw [k_eq]
    exact exact_one_below_prime pr p5 hh
  rw [if_neg bound]
  by_cases two : k=2
  · subst k
    constructor
    · intro test
      exact ⟨by by_contra! many; exact no_vertical_test (by decide) hp many test,by omega⟩
    · rintro ⟨proper,enough⟩ D
      exact copies_test (by omega) hh proper enough D
  · obtain ⟨b,hb⟩ := prime.odd_of_ne_two (by omega)
    have eq : (p:ℤ)=2*(b:ℤ)+1 := by exact_mod_cast hb
    rw [eq] at pr ⊢
    exact exact_below_prime hk hh (by omega) pr

#print axioms prime_test_iff

#print axioms exact_at_or_above_prime
#print axioms exact_one_below_prime

#print axioms interval_run_rigid
#print axioms prime_distinct_obstruction
#print axioms exact_below_prime
end Erdos142Prime
