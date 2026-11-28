import ModulosPeriodicos
import LinhasIndependentes
import Transferencia

/-!
# Optimal tests for independent row fillings at each fixed modulus

The only extra restriction on the lower test height is the need for two
rows to see a crossing, when q≥2 and k≥3.
-/
namespace Erdos142FixedRows
open Erdos142Periodic Erdos142Rows Erdos142Prime Erdos142Moduli

def CrossTest (k q h : ℤ) : Prop :=
  ∀ D : Set ℤ, Independent k q D ↔ NoCross k q h D

private theorem proper_of_test {k q h : ℤ} (hk : 2≤k) (hq : 0<q)
    (test : CrossTest k q h) : h<k := by
  by_contra! many
  have safe : Straight k q {0} := by
    intro a d al au hd du run
    have first := run 0 (by omega) (by omega)
    have next := run 1 (by omega) (by omega)
    simp only [Set.mem_singleton_iff,zero_mul,add_zero,one_mul,Int.emod_eq_of_lt al au] at first next
    rw [first,zero_add,Int.emod_eq_of_lt hd.le du] at next
    omega
  have no := (test {0}).1 (independent_of_straight hk hq safe)
  have eq := no 0 q hq (by
    intro j jl ju
    exact ⟨by simpa using mul_nonneg jl hq.le,
      by simpa using mul_lt_mul_of_pos_right (show j<h by omega) hq,by simp⟩)
  simp [hq.ne'] at eq
  omega

/-- If the crossing test is conclusive for every palette, the uniform test
is conclusive too. A palette passing the uniform test in h copies has
progression-free digits in a single row, so it may be used as a filling. -/
theorem uniform_of_cross {k q h : ℤ} (hk : 2≤k) (hq : 0<q) (hh : 0<h)
    (test : CrossTest k q h) : Test k q h := by
  have proper := proper_of_test hk hq test
  intro D
  refine ⟨?_,short_of_cyclic hk hq proper⟩
  intro plain
  have independent := (test D).2 (fun a d hd run => (plain ⟨a,d,hd,run⟩).elim)
  let F := Copies q 1 D
  have sub : F ⊆ D := by
    rintro x ⟨lo,hi,mem⟩
    rw [one_mul] at hi
    rwa [Int.emod_eq_of_lt lo hi] at mem
  have onefree : RunFree k F := by
    rintro ⟨a,d,hd,run⟩
    apply plain
    refine ⟨a,d,hd,?_⟩
    intro j jl ju
    obtain ⟨lo,hi,mem⟩ := run j jl ju
    have width := mul_le_mul_of_nonneg_right (show 1≤h by omega) hq.le
    exact ⟨lo,by omega,mem⟩
  have allRows (A : Set ℤ) (af : RunFree k A) : RunFree k (Fill q A D) := by
    have safe := independent A af (fun _ => F) (fun _ _ => sub) (fun _ _ => onefree)
    rintro ⟨a,d,hd,run⟩
    apply safe
    refine ⟨a,d,hd,?_⟩
    intro j jl ju
    obtain ⟨row,digit⟩ := run j jl ju
    exact ⟨row,Int.emod_nonneg _ hq.ne',by simpa using Int.emod_lt_of_pos (a+j*d) hq,
      by simpa only [Int.emod_emod] using digit⟩
  have full := (test_iff_all_rows (h:=k-1) hq (by omega) (by omega) (by omega) D).2 allRows
  exact (copies_test (h:=k-1) hq (by omega) (by omega) (by omega) D).1 full

private theorem two_to_cross {k q h : ℤ} (hk : 3≤k) (hq : 2≤q) (hh : 0<h)
    (test : CrossTest k q h) : 2≤h := by
  by_contra! small
  have one : h=1 := by omega
  subst h
  have emptyTest : NoCross k q 1 Set.univ := by
    intro a d _ run
    obtain ⟨lo,hi,_⟩ := run 0 (by omega) (by omega)
    obtain ⟨lo',hi',_⟩ := run (k-1) (by omega) (by omega)
    simp only [zero_mul,add_zero,one_mul] at lo hi hi'
    rw [Int.ediv_eq_zero_of_lt lo hi,Int.ediv_eq_zero_of_lt lo' hi']
  have straight := (independent_iff_straight (by omega : 2≤k)
    (by omega : 0<q) Set.univ).1 ((test _).2 emptyTest)
  have eq := straight (q-1) 1 (by omega) (by omega) (by decide) (by omega)
    (fun _ _ _ => Set.mem_univ _)
  have above : 1≤(q-1+(k-1)*1)/q := (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
  have below : (q-1+(k-1)*1)/q<k-1 := (Int.ediv_lt_iff_lt_mul (by omega)).2
    (by nlinarith only [mul_pos (show 0<k-2 by omega) (show 0<q-1 by omega)])
  omega

private theorem crosses {k q h a d : ℤ} {D : Set ℤ} (_hk : 2≤k) (hq : 0<q)
    (hd : 0<d) (al : 0≤a) (au : a<q) (beyond : q≤a+(k-1)*d)
    (fits : a+(k-1)*d<h*q) (mem : ∀ j : ℤ, 0≤j → j<k → (a+j*d)%q∈D) :
    ¬NoCross k q h D := by
  intro no
  have eq := no a d hd (by
    intro j jl ju
    have bound := mul_le_mul_of_nonneg_right (show j≤k-1 by omega) hd.le
    exact ⟨add_nonneg al (mul_nonneg jl hd.le),by omega,mem j jl ju⟩)
  rw [Int.ediv_eq_zero_of_lt al au] at eq
  have positive : 1≤(a+(k-1)*d)/q := (Int.le_ediv_iff_mul_le hq).2 (by simpa)
  omega

private theorem coset_crosses {q k h g t s : ℤ} {D : Set ℤ} (hk : 2≤k)
    (hh : 2≤h) (gp : 0<g) (tp : 0<t) (qp : q=g*t) (sl : 0≤s) (su : s<g)
    (space : k≤h*t) (covers : ∀ v : ℤ, 0≤v → v<t → s+g*v∈D) : ¬NoCross k q h D := by
  let i := max 0 (t-k+1)
  have il : 0 ≤ i := le_max_left _ _
  have iu : i<t := max_lt (by omega) (by omega)
  have past : t ≤ i+k-1 := by have := le_max_right 0 (t-k+1);dsimp [i];omega
  have endCap : i+k≤h*t := by
    dsimp [i]
    have ht := mul_le_mul_of_nonneg_right hh tp.le
    rcases le_total (t-k+1) 0 with small | large
    · rw [max_eq_left small];omega
    · rw [max_eq_right large];omega
  have qpos : 0<q := qp ▸ mul_pos gp tp
  have low := mul_nonneg gp.le il
  have initial := mul_le_mul_of_nonneg_left (show i≤t-1 by omega) gp.le
  have crossing := mul_le_mul_of_nonneg_left past gp.le
  have last := mul_le_mul_of_nonneg_left (show i+k-1≤h*t-1 by omega) gp.le
  apply crosses hk qpos gp (a:=s+g*i) (by omega) (by nlinarith only [qp,su,initial])
    (by nlinarith only [qp,crossing,sl]) (by rw [qp];nlinarith only [last,su])
  intro j _ _
  rw [show s+g*i+j*g=s+g*(i+j) by ring,qp,coset_formula gp tp sl su]
  exact covers _ (Int.emod_nonneg _ tp.ne') (Int.emod_lt_of_pos _ tp)

private theorem from_long {q l b k h : ℤ} (fac : LeastFactor q l b) (hk : 2≤k)
    (hh : 2≤h) (proper : h<k) (long : q-b<k) (space : k≤h*l) : CrossTest k q h := by
  have lp := fac.factor
  have bp := fac.blocks
  have qp := fac.product
  have pos : 0<q := qp ▸ mul_pos bp (by omega)
  intro D
  refine ⟨test_of_independent hk pos proper,fun no => independent_of_straight hk pos ?_⟩
  intro a d _ _ hd du run
  obtain ⟨g,t,s,gp,st,order,sl,su,cover⟩ := long_coset fac long hd du run
  have fit := mul_le_mul_of_nonneg_left st (show 0≤h by omega)
  exact (coset_crosses hk hh gp (by omega) order sl su (by omega : k≤h*t) cover no).elim

private theorem prime_gap_crosses {p h z : ℤ} {D : Set ℤ} (prime : Prime p) (hp : 5≤p)
    (two : 2≤h) (zl : 0≤z) (zu : z<p)
    (rest : ∀ x : ℤ, 0≤x → x<p → x≠z → x∈D) : ¬NoCross (p-1) p h D := by
  have pos : 0<p := by omega
  have room := mul_le_mul_of_nonneg_right two pos.le
  have good {a d m : ℤ} (align : a=z+d+m*p) (unit : ¬p ∣ d)
      (j : ℤ) (jl : 0≤j) (ju : j<p-1) : (a+j*d)%p∈D := by
    apply rest _ (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos)
    intro equal
    have congr : Int.ModEq p (a+j*d) z := by
      change (a+j*d)%p=z%p
      rwa [Int.emod_eq_of_lt zl zu]
    obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp congr
    have dvd : p ∣ (j+1)*d := ⟨-w-m,by linear_combination -hw-align⟩
    have impossible := small_dvd pos (by omega : -p<j+1) (by omega : j+1<p)
      ((prime.dvd_or_dvd dvd).resolve_right unit)
    omega
  have u1 : ¬p ∣ 1 := fun dv => by have := Int.le_of_dvd (by decide : (0:ℤ)<1) dv;omega
  have u2 : ¬p ∣ 2 := fun dv => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) dv;omega
  by_cases first : z=0
  · exact crosses (by omega) pos (by decide : (0:ℤ)<2) (a:=2) (by decide) (by omega)
      (by omega) (by omega) (good (m:=0) (by omega) u2)
  by_cases last : z=p-1
  · exact crosses (by omega) pos (by decide : (0:ℤ)<2) (a:=1) (by decide) (by omega)
      (by omega) (by omega) (good (m:=(-1)) (by omega) u2)
  exact crosses (by omega) pos (by decide : (0:ℤ)<1) (a:=z+1) (by omega) (by omega)
    (by omega) (by omega) (good (m:=0) (by omega) u1)

private theorem from_prime_gap {p h : ℤ} (prime : Prime p) (hp : 5≤p)
    (hh : 2≤h) (proper : h<p-1) : CrossTest (p-1) p h := by
  have pos : 0<p := by omega
  intro D
  refine ⟨test_of_independent (by omega) pos proper,
    fun no => independent_of_straight (by omega) pos ?_⟩
  intro a d _ _ hd du run
  let z := (a+(p-1)*d)%p
  apply False.elim
  apply prime_gap_crosses (z:=z) prime hp hh (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos) _ no
  intro x xl xu other
  obtain ⟨j,hj,eq⟩ := full_orbit (a:=a) prime pos hd du (show x∈Set.Ico 0 p from ⟨xl,xu⟩)
  change (a+j*d)%p=x at eq
  have last : j≠p-1 := by rintro rfl;exact other eq.symm
  exact eq ▸ run j hj.1 (by have := hj.2;omega)

/-- The complete fixed-modulus classification for independently filled rows.
For q≥2 and k≥3 the least height is max(2,H), where H is the least
height of the uniform digit test. In the other cases the heights coincide. -/
theorem all_independent (q : ℕ) (hq : 0<q) {k h : ℤ} (hk : 2≤k) (hh : 0<h) :
    CrossTest k (q:ℤ) h ↔ h<k ∧ Adequate q k h ∧ (2≤q ∧ 3≤k → 2≤h) := by
  have pos : 0<(q:ℤ) := by exact_mod_cast hq
  constructor
  · intro test
    obtain ⟨proper,enough⟩ := (all_moduli q hq hk hh).1 (uniform_of_cross hk pos hh test)
    exact ⟨proper,enough,fun ⟨q2,k3⟩ => two_to_cross k3 (by exact_mod_cast q2) hh test⟩
  · rintro ⟨proper,adequate,crossing⟩
    by_cases half : k≤2*h
    · exact independent_iff_test hk pos proper half
    by_cases one : q=1
    · subst q
      intro D
      have straight : Straight k 1 D := by intro r d _ _ hd du;omega
      exact ⟨test_of_independent hk (by norm_num) proper,
        fun _ => independent_of_straight hk (by norm_num) straight⟩
    have two := crossing ⟨by omega,by omega⟩
    by_cases gap : q.Prime ∧ k+1=(q:ℤ) ∧ 2<k
    · obtain ⟨prime,eq,high⟩ := gap
      obtain ⟨v,hv⟩ := prime.odd_of_ne_two (by omega)
      have big : 5≤(q:ℤ) := by omega
      rw [show k=(q:ℤ)-1 by omega]
      exact from_prime_gap (Nat.prime_iff_prime_int.mp prime) big two (by omega)
    · simp only [Adequate,if_neg one,if_neg gap] at adequate
      split at adequate
      · rename_i long
        exact from_long (canonical (by omega : 2≤q)) hk two proper long adequate
      · exact (half adequate).elim

/-- Apply the smaller, fixed-modulus digit test directly to the catalogue's
extremal number. Only h actual copies have to be tested. -/
theorem fixed_extremal_transfer {k L h q : ℕ} (hk : 2≤k) (hh : 0<h)
    (proper : h<k) (enough : Adequate q k h) (room : L<q) (D : Finset ℕ)
    (digits : D ⊆ Finset.Icc 0 L)
    (checked : RunFree (k:ℤ) (Copies (q:ℤ) (h:ℤ) (Erdos142Transfer.Lift (D : Set ℕ))))
    (n : ℕ) : D.card * Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k ((n-1)*q+L+1) := by
  have test := (all_moduli q (by omega) (by exact_mod_cast hk) (by exact_mod_cast hh)).2
    ⟨by exact_mod_cast proper,enough⟩
  have cyclic := (test _).1 checked
  apply Erdos142Transfer.extremal_transfer (h:=k-1) hk (by omega) (by omega) (by omega)
    room D digits _ n
  exact short_of_cyclic (by exact_mod_cast hk) (by omega) (by omega) cyclic

/-- At length four, every nontrivial fixed modulus has exactly the same
two successful heights. This applies to each modulus individually. -/
theorem four_fixed {q : ℕ} (hq : 2≤q) {h : ℤ} (hh : 0<h) :
    Test 4 (q:ℤ) h ↔ h=2 ∨ h=3 := by
  rw [all_moduli q (by omega) (by decide) hh]
  by_cases small : q≤7
  · have f2 : Nat.minFac 2=2 := by decide
    have f3 : Nat.minFac 3=3 := Nat.prime_three.minFac_eq
    have f4 : Nat.minFac 4=2 := by decide
    have f6 : Nat.minFac 6=2 := by decide
    have f7 : Nat.minFac 7=7 := Nat.prime_seven.minFac_eq
    interval_cases q <;> norm_num [Adequate,f2,f3,f4,f6,f7,Nat.prime_five] <;> omega
  have fac := canonical hq
  have cap := mul_le_mul_of_nonneg_left fac.factor fac.blocks.le
  have prod := fac.product
  have gap : ¬(q.Prime ∧ 4+1=(q:ℤ) ∧ (2:ℤ)<4) := by omega
  have short : ¬((q:ℤ)-((q/q.minFac:ℕ):ℤ)<4) := by omega
  rw [Adequate,if_neg (show q≠1 by omega),if_neg gap,if_neg short]
  omega

theorem four_independent {q : ℕ} (hq : 2≤q) {h : ℤ} (hh : 0<h) :
    CrossTest 4 (q:ℤ) h ↔ h=2 ∨ h=3 := by
  constructor
  · intro test
    exact (four_fixed hq hh).1 (uniform_of_cross (by decide) (by omega) hh test)
  · intro heights
    exact independent_iff_test (by decide) (by omega) (by omega) (by omega)

#print axioms all_independent
#print axioms uniform_of_cross
#print axioms fixed_extremal_transfer
#print axioms four_fixed
#print axioms four_independent
end Erdos142FixedRows
