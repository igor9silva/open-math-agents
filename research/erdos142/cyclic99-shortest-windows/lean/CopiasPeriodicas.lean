import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How many copies of a period detect a modular arithmetic progression?

The cyclic convention forbids a nonzero step even if its additive order is
smaller than the progression length. Every progression consists of k terms.
The interval convention requires a positive ordinary integer step.
-/
namespace Erdos142Periodic

def RunFree (k : ℤ) (A : Set ℤ) : Prop :=
  ¬ ∃ a d : ℤ, 0 < d ∧ ∀ j : ℤ, 0 ≤ j → j < k → a+j*d ∈ A

def CyclicFree (k q : ℤ) (D : Set ℤ) : Prop :=
  ¬ ∃ a d : ℤ, 0 ≤ a ∧ a < q ∧ 0 < d ∧ d < q ∧
    ∀ j : ℤ, 0 ≤ j → j < k → (a+j*d)%q ∈ D

def Copies (q h : ℤ) (D : Set ℤ) : Set ℤ :=
  {x | 0 ≤ x ∧ x < h*q ∧ x%q ∈ D}

private theorem within {a t q h : ℤ} (ha : a < q) (hq : 0 ≤ q) (ht : t < h) :
    a+t*q < h*q := by
  have prod := mul_le_mul_of_nonneg_right (show t+1 ≤ h by omega) hq
  linarith [show (t+1)*q = t*q+q by ring]

private theorem rem_normalize (a d j q : ℤ) :
    ((a%q)+j*(d%q))%q = (a+j*d)%q := by
  rw [Int.add_emod, Int.add_emod a]
  simp [Int.mul_emod]

/-- For positive q and h<k, h consecutive copies are a complete test once
k≤2h. Reversing a wrapped progression exchanges its two possible wrap
counts t and k−1−t. -/
theorem copies_test {k q h : ℤ} (hq : 0 < q) (hh : 0 < h) (proper : h < k)
    (enough : k ≤ 2*h) (D : Set ℤ) :
    RunFree k (Copies q h D) ↔ CyclicFree k q D := by
  constructor
  · intro plain
    rintro ⟨a,d,ha₀,haq,hd₀,hdq,rows⟩
    let e := a+(k-1)*d
    let c := e%q
    let t := e/q
    have hdecomp : c+t*q = a+(k-1)*d := by
      simpa [c,t,e,mul_comm] using Int.emod_add_mul_ediv e q
    have hc₀ : 0 ≤ c := Int.emod_nonneg _ hq.ne'
    have hcq : c < q := Int.emod_lt_of_pos _ hq
    apply plain
    by_cases ht : t < h
    · refine ⟨a,d,hd₀,?_⟩
      intro j hj he
      have up := mul_le_mul_of_nonneg_right (show j ≤ k-1 by omega) hd₀.le
      have last := within hcq hq.le ht
      exact ⟨by nlinarith [mul_nonneg hj hd₀.le], by omega, rows j hj he⟩
    · have hrev : k-1-t < h := by omega
      have last := within haq hq.le hrev
      have endpoint : c+(k-1)*(q-d) = a+(k-1-t)*q := by
        linear_combination hdecomp
      have step : 0 < q-d := by omega
      refine ⟨c,q-d,step,?_⟩
      intro j hj he
      have up := mul_le_mul_of_nonneg_right (show j ≤ k-1 by omega) step.le
      have hz : c+j*(q-d) = (a+(k-1-j)*d) + q*(j-t) := by
        linear_combination hdecomp
      refine ⟨by nlinarith [mul_nonneg hj step.le], by omega, ?_⟩
      rw [hz]
      simpa using rows (k-1-j) (by omega) (by omega)
  · intro cyclic
    rintro ⟨a,d,hd,rows⟩
    obtain ⟨ha₀,_,_⟩ := rows 0 (by omega) (by omega)
    simp only [zero_mul,add_zero] at ha₀
    obtain ⟨_,hlast,_⟩ := rows (k-1) (by omega) (by omega)
    have dn : d%q ≠ 0 := by
      intro hz
      have divides : q ∣ d := Int.dvd_of_emod_eq_zero hz
      have big : q ≤ d := Int.le_of_dvd hd divides
      have p₁ := mul_le_mul_of_nonneg_right (show h ≤ k-1 by omega) hq.le
      have p₂ := mul_le_mul_of_nonneg_left big (show 0 ≤ k-1 by omega)
      omega
    apply cyclic
    refine ⟨a%q,d%q,Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq,
      lt_of_le_of_ne (Int.emod_nonneg _ hq.ne') (Ne.symm dn),Int.emod_lt_of_pos _ hq,?_⟩
    intro j hj he
    rw [rem_normalize]
    exact (rows j hj he).2.2

/-- A full period of size two supplies a counterexample to every proposed
smaller universal number of copies under the nonzero-step convention. -/
theorem insufficient_copies {h k : ℤ} (hh : 0 < h) (few : 2*h < k) :
    RunFree k (Copies 2 h Set.univ) ∧ ¬ CyclicFree k 2 Set.univ := by
  constructor
  · rintro ⟨a,d,hd,rows⟩
    have start := (rows 0 (by omega) (by omega)).1
    have last := (rows (k-1) (by omega) (by omega)).2.1
    simp only [zero_mul,add_zero] at start
    have big := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ k-1 by omega)
    simp only [mul_one] at big
    omega
  · intro free
    exact free ⟨0,1,by decide,by decide,by decide,by decide,fun _ _ _ => Set.mem_univ _⟩


/-- More than k−1 copies also fail as a universal test. A fixed digit gives
a vertical integer progression of positive step q. -/
theorem excessive_copies {h k : ℤ} (hk : 2 ≤ k) (many : k ≤ h) :
    CyclicFree k 2 {0} ∧ ¬RunFree k (Copies 2 h {0}) := by
  constructor
  · rintro ⟨a,d,ha,ha',hd,hd',rows⟩
    have z := rows 0 (by omega) (by omega)
    have o := rows 1 (by omega) (by omega)
    simp only [Set.mem_singleton_iff,zero_mul,add_zero,one_mul] at z o
    omega
  · intro plain
    apply plain
    refine ⟨0,2,by decide,?_⟩
    intro j hj hj'
    change 0 ≤ 0+j*2 ∧ 0+j*2 < h*2 ∧ (0+j*2)%2 ∈ ({0} : Set ℤ)
    refine ⟨by omega,by omega,by simp⟩

/-- Exact classification of universal finite tests by their number of copies. -/
theorem exact_test_sizes {k h : ℤ} (hk : 2 ≤ k) (hh : 0 < h) :
    (∀ q : ℤ, 0 < q → ∀ D : Set ℤ, RunFree k (Copies q h D) ↔ CyclicFree k q D) ↔
      h < k ∧ k ≤ 2*h := by
  constructor
  · intro universal
    constructor
    · by_contra! many
      obtain ⟨cyclic,bad⟩ := excessive_copies hk many
      exact bad ((universal 2 (by decide) {0}).2 cyclic)
    · by_contra! few
      obtain ⟨plain,bad⟩ := insufficient_copies hh few
      exact bad ((universal 2 (by decide) Set.univ).1 plain)
  · rintro ⟨proper,enough⟩ q hq D
    exact copies_test hq hh proper enough D

theorem four_term_two_copy_test {q : ℤ} (hq : 0 < q) (D : Set ℤ) :
    RunFree 4 (Copies q 2 D) ↔ CyclicFree 4 q D :=
  copies_test hq (by decide) (by decide) (by decide) D

/-- m short bands at widely separated starts. -/
def Bands (k m : ℤ) (centre : ℤ → ℤ) : Set ℤ :=
  {x | ∃ z : ℤ, 0 ≤ z ∧ z < m ∧ centre z ≤ x ∧ x < centre z+k-1}

/-- A progression with small step must stay in one band. A progression with
a large step visits strictly increasing band indices. -/
theorem separated_bands_free {k m : ℤ} (hk : 2 ≤ k) (few : m < k)
    (centre : ℤ → ℤ) (separation : ∀ u v : ℤ, u < v → centre u + 2*k ≤ centre v) :
    RunFree k (Bands k m centre) := by
  rintro ⟨a,d,hd,rows⟩
  have pick (j : ℤ) : ∃ z : ℤ, (0 ≤ j ∧ j < k) →
      0 ≤ z ∧ z < m ∧ centre z ≤ a+j*d ∧ a+j*d < centre z+k-1 := by
    by_cases hj : 0 ≤ j ∧ j < k
    · obtain ⟨z,hz⟩ := rows j hj.1 hj.2
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose f hf using pick
  have advance (j : ℤ) (lo : 0 ≤ j) (hi : j+1 < k) :
      (d < k-1 → f (j+1) = f j) ∧ (k-1 ≤ d → f j < f (j+1)) := by
    obtain ⟨_,_,left,right⟩ := hf j ⟨lo,by omega⟩
    obtain ⟨_,_,left',right'⟩ := hf (j+1) ⟨by omega,hi⟩
    rw [show a+(j+1)*d = a+j*d+d by ring] at left' right'
    have mono : f j ≤ f (j+1) := by
      by_contra! rev
      have := separation _ _ rev
      omega
    constructor
    · intro small
      by_contra neq
      have gap := separation _ _ (show f j < f (j+1) by omega)
      omega
    · intro big
      by_contra! rev
      have eq : f (j+1)=f j := by omega
      rw [eq] at left' right'
      omega
  have natlast : (((k-1).toNat : ℕ) : ℤ) = k-1 := Int.toNat_of_nonneg (by omega)
  obtain ⟨f₀,_,left₀,right₀⟩ := hf 0 ⟨by omega,by omega⟩
  obtain ⟨_,fmax,left₁,right₁⟩ := hf (k-1) ⟨by omega,by omega⟩
  simp only [zero_mul,add_zero] at left₀ right₀
  by_cases small : d < k-1
  · have same (n : ℕ) (hn : (n:ℤ) < k) : f (n:ℤ) = f 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        push_cast at hn ⊢
        exact ((advance n (by exact_mod_cast Nat.zero_le n) hn).1 small).trans (ih (by omega))
    have eq := same (k-1).toNat (by omega)
    rw [natlast] at eq
    rw [eq] at left₁ right₁
    have big := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ k-1 by omega)
    simp only [mul_one] at big
    omega
  · have climb (n : ℕ) (hn : (n:ℤ) < k) : f 0 + (n:ℤ) ≤ f (n:ℤ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast at hn ⊢
        have step := (advance n (by exact_mod_cast Nat.zero_le n) hn).2 (by omega)
        have prev := ih (by omega)
        omega
    have endCap := climb (k-1).toNat (by omega)
    rw [natlast] at endCap
    omega

private def centre (b i : ℤ) := i*b+(i+1)/2

private def chosenDigits (k b : ℤ) : Set ℤ :=
  {x | (0 ≤ x ∧ x < k-1) ∨ (b+1 ≤ x ∧ x < b+k)}

private theorem copies_in_bands {k b h : ℤ} (hk : 3 ≤ k) (hb : 2*k ≤ b) :
    Copies (2*b+1) h (chosenDigits k b) ⊆ Bands k (2*h) (centre b) := by
  rintro x ⟨hx,hl,hD⟩
  let q := 2*b+1
  let i := x/q
  let z := x%q
  have qp : 0 < q := by dsimp [q]; omega
  have eq : z+i*q=x := by simpa [i,z,mul_comm] using Int.emod_add_mul_ediv x q
  have zi : 0 ≤ z := Int.emod_nonneg _ qp.ne'
  have il : 0 ≤ i := Int.ediv_nonneg hx qp.le
  have ih : i < h := by
    by_contra! larger
    have t := mul_le_mul_of_nonneg_right larger qp.le
    change x < h*q at hl
    omega
  change (0 ≤ z ∧ z < k-1) ∨ (b+1 ≤ z ∧ z < b+k) at hD
  rcases hD with z₀ | z₁
  · have c : centre b (2*i) = i*q := by
      dsimp [centre,q];rw [show (2*i+1)/2=i by omega];ring
    exact ⟨2*i,by omega,by omega,by rw [c];omega,by rw [c];omega⟩
  · have c : centre b (2*i+1) = i*q+b+1 := by
      dsimp [centre,q];rw [show (2*i+1+1)/2=i+1 by omega];ring
    exact ⟨2*i+1,by omega,by omega,by rw [c];omega,by rw [c];omega⟩

private theorem runs_in_digits {k b : ℤ} (hk : 3 ≤ k) (hb : 2*k ≤ b)
    {j : ℤ} (hj : 0 ≤ j) (he : j < k) :
    (j*(b+1))%(2*b+1) ∈ chosenDigits k b := by
  let u := j/2
  have hu : 0 ≤ u ∧ u < k-1 := by dsimp [u]; omega
  have parity : j = 2*u ∨ j = 2*u+1 := by dsimp [u]; omega
  rcases parity with even | odd
  · have eq : j*(b+1)=u+(2*b+1)*u := by linear_combination (b+1)*even
    rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hu.1 (by omega)]
    exact Or.inl hu
  · have eq : j*(b+1)=(b+1+u)+(2*b+1)*u := by linear_combination (b+1)*odd
    have lo : 0 ≤ b+1+u := by omega
    rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo (by omega)]
    exact Or.inr ⟨by omega,by omega⟩

private theorem twice_digit {b j : ℤ} (lo : 0 ≤ j) (hi : j < 2*b+1) :
    (2*((j*(b+1))%(2*b+1)))%(2*b+1) = j := by
  have div := Int.emod_add_mul_ediv (j*(b+1)) (2*b+1)
  have eq : 2*((j*(b+1))%(2*b+1)) =
      j+(2*b+1)*(j-2*((j*(b+1))/(2*b+1))) := by linear_combination 2*div
  rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi]

/-- The lower threshold is still sharp if the modular progression is required
to have k distinct residues. The construction works for every odd modulus
2b+1 with b≥2k, including arbitrarily large primes. -/
theorem sharp_with_distinct_residues {k h b : ℤ} (hh : 0 < h) (few : 2*h < k)
    (hb : 2*k ≤ b) :
    ∃ D : Set ℤ, D ⊆ Set.Ico 0 (2*b+1) ∧ RunFree k (Copies (2*b+1) h D) ∧
      (∀ j : ℤ, 0 ≤ j → j < k → (j*(b+1))%(2*b+1) ∈ D) ∧
      Set.InjOn (fun j : ℤ => (j*(b+1))%(2*b+1)) (Set.Ico 0 k) := by
  have hk : 3 ≤ k := by omega
  refine ⟨chosenDigits k b,?_,?_,fun j hj he => runs_in_digits hk hb hj he,?_⟩
  · rintro x (l | r) <;> exact ⟨by omega,by omega⟩
  · have spaced (u v : ℤ) (hlt : u < v) : centre b u+2*k ≤ centre b v := by
      have div : (u+1)/2 ≤ (v+1)/2 := by omega
      have mul := mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) (show 0 ≤ b by omega)
      dsimp [centre]
      linarith [show (u+1)*b = u*b+b by ring]
    have bands := separated_bands_free (by omega : 2 ≤ k) few (centre b) spaced
    rintro ⟨a,d,hd,all⟩
    exact bands ⟨a,d,hd,fun j h₀ h₁ => copies_in_bands hk hb (all j h₀ h₁)⟩
  · intro i hi j hj eq
    obtain ⟨il,iu⟩ := hi
    obtain ⟨jl,ju⟩ := hj
    have x := twice_digit (b:=b) il (by omega)
    have y := twice_digit (b:=b) jl (by omega)
    exact x.symm.trans ((congrArg (fun z : ℤ => (2*z)%(2*b+1)) eq).trans y)

/-- On row i keep precisely the residue digits in D. Subsets of this set
allow different restricted digit choices in each row. -/
def Fill (q : ℤ) (A D : Set ℤ) : Set ℤ :=
  {x | x/q ∈ A ∧ x%q ∈ D}

/-- A finite test on equally spaced adjacent rows characterizes uniform
filling on every progression-free row set, including infinite row sets. -/
theorem test_iff_all_rows {k q h : ℤ} (hq : 0 < q) (hh : 0 < h) (proper : h < k)
    (enough : k ≤ 2*h) (D : Set ℤ) :
    RunFree k (Copies q h D) ↔ ∀ A : Set ℤ, RunFree k A → RunFree k (Fill q A D) := by
  constructor
  · intro test A rowFree
    have cyclic := (copies_test hq hh proper enough D).1 test
    rintro ⟨a,d,hd,run⟩
    by_cases zero : d%q = 0
    · obtain ⟨v,eq⟩ := Int.dvd_of_emod_eq_zero zero
      have vp : 0 < v := by
        by_contra! h
        have := mul_nonpos_of_nonneg_of_nonpos hq.le h
        omega
      apply rowFree
      refine ⟨a/q,v,vp,?_⟩
      intro j hj he
      have member := (run j hj he).1
      have e : a+j*d = a+q*(j*v) := by rw [eq];ring
      rw [e] at member
      rwa [Int.add_mul_ediv_left _ _ hq.ne'] at member
    · apply cyclic
      refine ⟨a%q,d%q,Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq,
        lt_of_le_of_ne (Int.emod_nonneg _ hq.ne') (Ne.symm zero),Int.emod_lt_of_pos _ hq,?_⟩
      intro j hj he
      rw [rem_normalize]
      exact (run j hj he).2
  · intro allRows
    have free : RunFree k (Set.Ico 0 h) := by
      rintro ⟨a,d,hd,run⟩
      have lo := (run 0 (by omega) (by omega)).1
      have hi := (run (k-1) (by omega) (by omega)).2
      simp only [zero_mul,add_zero] at lo
      have big := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ k-1 by omega)
      simp only [mul_one] at big
      omega
    have full := allRows (Set.Ico 0 h) free
    rintro ⟨a,d,hd,run⟩
    apply full
    refine ⟨a,d,hd,?_⟩
    intro j hj he
    obtain ⟨lo,hi,hdigit⟩ := run j hj he
    let x := a+j*d
    have qr : x%q+q*(x/q)=x := Int.emod_add_mul_ediv x q
    have hiq : x/q < h := by
      by_contra! large
      have pq := mul_le_mul_of_nonneg_left large hq.le
      have rem := Int.emod_nonneg x hq.ne'
      change x < h*q at hi
      rw [mul_comm h q] at hi
      omega
    exact ⟨⟨Int.ediv_nonneg lo hq.le,hiq⟩,hdigit⟩

#print axioms copies_test
#print axioms insufficient_copies
#print axioms excessive_copies
#print axioms exact_test_sizes
#print axioms four_term_two_copy_test
#print axioms separated_bands_free
#print axioms sharp_with_distinct_residues
#print axioms test_iff_all_rows
end Erdos142Periodic
