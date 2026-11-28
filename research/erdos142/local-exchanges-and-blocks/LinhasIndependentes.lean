import CopiasPeriodicas

/-!
# A finite test for independent, progression-free fillings of rows

A palette may itself contain progressions. The finite test allows them
inside a single row and forbids those that cross a row boundary. All
residues and quotients use Euclidean division with positive modulus.
-/
namespace Erdos142Rows
open Erdos142Periodic

/-- Every integer k-AP in the finite test fits in one row. -/
def NoCross (k q h : ℤ) (D : Set ℤ) : Prop :=
  ∀ a d : ℤ, 0 < d → (∀ j : ℤ, 0 ≤ j → j < k → a+j*d ∈ Copies q h D) →
    a/q = (a+(k-1)*d)/q

/-- Along any modular progression of nonzero step, the canonical residues
have either zero wraps or a wrap at every step. -/
def Straight (k q : ℤ) (D : Set ℤ) : Prop :=
  ∀ r e : ℤ, 0 ≤ r → r < q → 0 < e → e < q →
    (∀ j : ℤ, 0 ≤ j → j < k → (r+j*e)%q ∈ D) →
    (r+(k-1)*e)/q = 0 ∨ (r+(k-1)*e)/q = k-1

/-- The residue set in each row can be chosen independently. -/
def Rows (q : ℤ) (A : Set ℤ) (F : ℤ → Set ℤ) : Set ℤ :=
  {x | x/q ∈ A ∧ x%q ∈ F (x/q)}

def Independent (k q : ℤ) (D : Set ℤ) : Prop :=
  ∀ A : Set ℤ, RunFree k A → ∀ F : ℤ → Set ℤ,
    (∀ i ∈ A, F i ⊆ D) → (∀ i ∈ A, RunFree k (F i)) → RunFree k (Rows q A F)

private theorem within {a t q h : ℤ} (ha : a < q) (hq : 0 ≤ q) (ht : t < h) :
    a+t*q < h*q := by
  have prod := mul_le_mul_of_nonneg_right (show t+1 ≤ h by omega) hq
  linarith [show (t+1)*q=t*q+q by ring]

/-- A boundary crossing whose normalized run has t wraps can be reversed
to have k−1−t wraps. Both orientations still cross if 0<t<k−1. -/
theorem straight_of_test {k q h : ℤ} (hq : 0<q) (_hk : 2≤k) (enough : k≤2*h)
    {D : Set ℤ} (test : NoCross k q h D) : Straight k q D := by
  intro a d ha haq hd hdq mem
  let c := (a+(k-1)*d)%q
  let t := (a+(k-1)*d)/q
  have split : c+t*q=a+(k-1)*d := by
    simpa [c,t,mul_comm] using Int.emod_add_mul_ediv (a+(k-1)*d) q
  have low : 0≤c := Int.emod_nonneg _ hq.ne'
  have hi : c<q := Int.emod_lt_of_pos _ hq
  by_cases fits : t<h
  · left
    have short := within hi hq.le fits
    have same := test a d hd (by
      intro j hj he
      have p := mul_le_mul_of_nonneg_right (show j≤k-1 by omega) hd.le
      exact ⟨by nlinarith [mul_nonneg hj hd.le],by omega,mem j hj he⟩)
    rwa [Int.ediv_eq_zero_of_lt ha haq,eq_comm] at same
  · right
    have revfits : k-1-t < h := by omega
    have last : c+(k-1)*(q-d)=a+q*(k-1-t) := by linear_combination split
    have short := within haq hq.le revfits
    rw [mul_comm (k-1-t) q] at short
    have step : 0<q-d := by omega
    have same := test c (q-d) step (by
      intro j hj he
      have p := mul_le_mul_of_nonneg_right (show j≤k-1 by omega) step.le
      have id : c+j*(q-d)=(a+(k-1-j)*d)+q*(j-t) := by linear_combination split
      refine ⟨by nlinarith [mul_nonneg hj step.le],by omega,?_⟩
      rw [id,Int.add_mul_emod_self_left]
      exact mem _ (by omega) (by omega))
    rw [Int.ediv_eq_zero_of_lt low hi,last,Int.add_mul_ediv_left _ _ hq.ne',
      Int.ediv_eq_zero_of_lt ha haq] at same
    change t=k-1
    omega

private theorem row_formula (a d j : ℤ) {q : ℤ} (hq : 0<q) :
    (a+j*d)/q = (a%q+j*(d%q))/q+(a/q+j*(d/q)) := by
  have ea := Int.emod_add_mul_ediv a q
  have ed := Int.emod_add_mul_ediv d q
  have id : a+j*d=(a%q+j*(d%q))+q*(a/q+j*(d/q)) := by
    linear_combination -ea-j*ed
  rw [id,Int.add_mul_ediv_left _ _ hq.ne']

private theorem norm_rem (a d j q : ℤ) :
    (a%q+j*(d%q))%q=(a+j*d)%q := by
  rw [Int.add_emod,Int.add_emod a]
  simp [Int.mul_emod]

/-- Rectification forces the quotient coordinates of every progression
to be an ordinary progression with a nonnegative step. -/
theorem rows_project {k q : ℤ} (_hk : 2≤k) (hq : 0<q) {D : Set ℤ}
    (straight : Straight k q D) {a d : ℤ} (hd : 0<d)
    (digits : ∀ j : ℤ, 0≤j → j<k → (a+j*d)%q ∈ D) :
    ∃ v : ℤ, 0≤v ∧ ∀ j : ℤ, 0≤j → j<k → (a+j*d)/q=a/q+j*v := by
  let r := a%q
  let e := d%q
  have rl : 0≤r := Int.emod_nonneg _ hq.ne'
  have ru : r<q := Int.emod_lt_of_pos _ hq
  have el : 0≤e := Int.emod_nonneg _ hq.ne'
  have eu : e<q := Int.emod_lt_of_pos _ hq
  have base : 0≤d/q := Int.ediv_nonneg hd.le hq.le
  have project := fun j => row_formula a d j hq
  change ∀ j : ℤ, (a+j*d)/q=(r+j*e)/q+(a/q+j*(d/q)) at project
  by_cases ez : e=0
  · refine ⟨d/q,base,?_⟩
    intro j _ _
    rw [project,ez,mul_zero,add_zero,Int.ediv_eq_zero_of_lt rl ru,zero_add]
  have mem (j : ℤ) (hj : 0≤j) (he : j<k) : (r+j*e)%q∈D := by
    rw [show (r+j*e)%q=(a+j*d)%q from norm_rem a d j q]
    exact digits _ hj he
  rcases straight r e rl ru (by omega) eu mem with first | last
  · refine ⟨d/q,base,?_⟩
    intro j hj he
    have rem := Int.emod_add_mul_ediv (r+(k-1)*e) q
    rw [first,mul_zero,add_zero] at rem
    have lim := Int.emod_lt_of_pos (r+(k-1)*e) hq
    have up := mul_le_mul_of_nonneg_right (show j≤k-1 by omega) el
    rw [project,Int.ediv_eq_zero_of_lt (by nlinarith [mul_nonneg hj el]) (by omega),zero_add]
  · refine ⟨d/q+1,by omega,?_⟩
    intro j hj he
    have rem := Int.emod_add_mul_ediv (r+(k-1)*e) q
    rw [last] at rem
    have low := Int.emod_nonneg (r+(k-1)*e) hq.ne'
    have up := mul_le_mul_of_nonneg_right (show j≤k-1 by omega) (show 0≤q-e by omega)
    have ed : r+j*e=(r-j*(q-e))+q*j := by ring
    have jb : 0 ≤ r-j*(q-e) := by nlinarith only [rem,low,up]
    have jt : r-j*(q-e)<q := by nlinarith only [ru,mul_nonneg hj (show 0≤q-e by omega)]
    rw [project,ed,Int.add_mul_ediv_left _ _ hq.ne',Int.ediv_eq_zero_of_lt jb jt];ring

theorem independent_of_straight {k q : ℤ} (hk : 2≤k) (hq : 0<q)
    {D : Set ℤ} (straight : Straight k q D) : Independent k q D := by
  intro A ha F sub hf
  rintro ⟨a,d,hd,run⟩
  obtain ⟨v,hv,proj⟩ := rows_project hk hq straight hd
    (fun j hj he => sub _ (run j hj he).1 (run j hj he).2)
  by_cases pos : 0<v
  · apply ha
    exact ⟨a/q,v,pos,fun j hj he => (proj j hj he) ▸ (run j hj he).1⟩
  · have flat : v=0 := by omega
    have initial := (run 0 (by omega) (by omega)).1
    simp only [zero_mul,add_zero] at initial
    apply hf _ initial
    refine ⟨a%q,d,hd,?_⟩
    intro j hj he
    have level := proj j hj he
    rw [flat,mul_zero,add_zero] at level
    have dig := (run j hj he).2
    rw [level] at dig
    have eq := Int.emod_add_mul_ediv (a+j*d) q
    rw [level] at eq
    have id : a%q+j*d=(a+j*d)%q := by
      linear_combination (Int.emod_add_mul_ediv a q)-eq
    rwa [id]

private theorem interval_free {k h : ℤ} (hk : 2≤k) (ht : h<k) :
    RunFree k (Set.Ico 0 h) := by
  rintro ⟨a,d,hd,run⟩
  have lower := (run 0 (by omega) (by omega)).1
  have upper := (run (k-1) (by omega) (by omega)).2
  simp only [zero_mul,add_zero] at lower
  have span := mul_le_mul_of_nonneg_left (show 1≤d by omega) (show 0≤k-1 by omega)
  simp only [mul_one] at span;omega

/-- Omitting either endpoint of a k-term progression makes every subset
of its remaining k−1 terms progression-free. -/
private theorem short_free {k d c s : ℤ} (hk : 2≤k) (hd : 0<d) (F : Set ℤ)
    (bound : ∀ x ∈ F, ∃ i : ℤ, s≤i ∧ i<s+k-1 ∧ x=c+i*d) : RunFree k F := by
  rintro ⟨a,t,ht,run⟩
  obtain ⟨u,hu,_,first⟩ := bound _ (run 0 (by omega) (by omega))
  obtain ⟨v,_,_,next⟩ := bound _ (run 1 (by omega) (by omega))
  obtain ⟨w,_,hw,last⟩ := bound _ (run (k-1) (by omega) (by omega))
  simp only [zero_mul,add_zero] at first
  simp only [one_mul] at next
  have diff : t=(v-u)*d := by linear_combination next-first
  have div : d ∣ t := ⟨v-u,by rw [diff,mul_comm]⟩
  have td := Int.le_of_dvd ht div
  have span := mul_le_mul_of_nonneg_left td (show 0≤k-1 by omega)
  have narrow := mul_le_mul_of_nonneg_right (show w≤u+k-2 by omega) hd.le
  nlinarith only [span,narrow,first,last,hd]

theorem test_of_independent {k q h : ℤ} (hk : 2≤k) (hq : 0<q) (proper : h<k)
    {D : Set ℤ} (all : Independent k q D) : NoCross k q h D := by
  intro a d hd run
  by_contra cross
  let A := Set.Ico (0:ℤ) h
  let F := fun i : ℤ => {x : ℤ | ∃ j : ℤ, 0≤j ∧ j<k ∧ (a+j*d)/q=i ∧ x=(a+j*d)%q}
  have sub (i : ℤ) (_ : i∈A) : F i ⊆ D := by
    rintro x ⟨j,hj,he,_,rfl⟩
    exact (run j hj he).2.2
  have short (i : ℤ) (_ : i∈A) : RunFree k (F i) := by
    let s : ℤ := if i=a/q then 0 else 1
    apply short_free (c:=a-q*i) (s:=s) hk hd
    rintro x ⟨j,hj,he,row,rfl⟩
    refine ⟨j,?_,?_,?_⟩
    · by_cases zero : j=0
      · subst j;simp only [zero_mul,add_zero] at row
        simp [s,row]
      · have positive : 1≤j := by omega
        dsimp [s];split <;> omega
    · by_cases first : i=a/q
      · have before : j≠k-1 := by
          intro eq;subst j;exact cross (first.symm.trans row.symm)
        simp only [s,first,if_true];omega
      · simp only [s,first,if_false];omega
    · have eq := Int.emod_add_mul_ediv (a+j*d) q
      rw [row] at eq
      linear_combination eq
  apply all A (interval_free hk proper) F sub short
  refine ⟨a,d,hd,?_⟩
  intro j hj he
  have mem := run j hj he
  let x := a+j*d
  have bound : x/q<h := by
    by_contra! high
    have m := mul_le_mul_of_nonneg_left high hq.le
    have eq := Int.emod_add_mul_ediv x q
    have r := Int.emod_nonneg x hq.ne'
    have e : x<h*q := mem.2.1
    rw [mul_comm h q] at e;omega
  exact ⟨⟨Int.ediv_nonneg mem.1 hq.le,bound⟩,j,hj,he,rfl,rfl⟩

/-- A palette allows independent arbitrary progression-free row fillings
exactly when no progression crosses a boundary in h full adjacent copies.
The test is valid for ceil(k/2) ≤ h < k. -/
theorem independent_iff_test {k q h : ℤ} (hk : 2≤k) (hq : 0<q) (proper : h<k)
    (enough : k≤2*h) (D : Set ℤ) : Independent k q D ↔ NoCross k q h D :=
  ⟨test_of_independent hk hq proper,fun test =>
    independent_of_straight hk hq (straight_of_test hq hk enough test)⟩

theorem independent_iff_straight {k q : ℤ} (hk : 2≤k) (hq : 0<q) (D : Set ℤ) :
    Independent k q D ↔ Straight k q D :=
  ⟨fun all => straight_of_test (h:=k-1) hq hk (by omega)
    (test_of_independent hk hq (by omega) all),independent_of_straight hk hq⟩

/-- The exact number of full rows for a universal boundary-crossing test.
A palette modulo two already witnesses both failures outside this range. -/
theorem exact_independent_test_sizes {k h : ℤ} (hk : 2≤k) (hh : 0<h) :
    (∀ q : ℤ, 0<q → ∀ D : Set ℤ, Independent k q D ↔ NoCross k q h D) ↔
      h<k ∧ k≤2*h := by
  constructor
  · intro all
    constructor
    · by_contra! many
      have cyclic := (excessive_copies (h:=h) hk many).1
      have straight : Straight k 2 {0} := by
        intro a d ha haq hd hdq mem
        exact (cyclic ⟨a,d,ha,haq,hd,hdq,mem⟩).elim
      have test := (all 2 (by decide) {0}).1 (independent_of_straight hk (by decide) straight)
      have absurd := test 0 2 (by decide) (by
        intro j hj he
        change 0≤0+j*2 ∧ 0+j*2<h*2 ∧ (0+j*2)%2 ∈ ({0} : Set ℤ)
        exact ⟨by omega,by omega,by simp⟩)
      omega
    · by_contra! few
      have free := (insufficient_copies hh few).1
      have test : NoCross k 2 h Set.univ := by
        intro a d hd run
        exact (free ⟨a,d,hd,run⟩).elim
      have straight := (independent_iff_straight hk (by decide : (0:ℤ)<2) Set.univ).1
        ((all 2 (by decide) Set.univ).2 test)
      have absurd := straight 0 1 (by decide) (by decide) (by decide) (by decide)
        (fun _ _ _ => Set.mem_univ _)
      omega
  · rintro ⟨proper,enough⟩ q hq D
    exact independent_iff_test hk hq proper enough D

#print axioms exact_independent_test_sizes
#print axioms rows_project
#print axioms independent_iff_test
#print axioms independent_iff_straight
end Erdos142Rows
