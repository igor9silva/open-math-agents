import PrimosPeriodicos
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The optimal number of copies for any fixed modulus

The smallest prime divisor controls when a long modular progression already
contains an entire residue class of equally spaced sites.
-/
namespace Erdos142Moduli
open Erdos142Periodic Erdos142Prime

/-- Write d = g u, q = g t, with t the nontrivial orbit length. -/
private theorem decompose {q d : ℤ} (hd : 0<d) (du : d<q) :
    ∃ g t u : ℤ, 0<g ∧ 2≤t ∧ q=g*t ∧ d=g*u ∧ IsCoprime u t := by
  let n := q.toNat
  let m := d.toNat
  let g := m.gcd n
  let t := n/g
  let u := m/g
  have de : (m:ℤ)=d := Int.toNat_of_nonneg hd.le
  have qe : (n:ℤ)=q := Int.toNat_of_nonneg (by omega)
  have mp : 0<m := by omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  have qeq : t*g=n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have deq : u*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ut : u<t := (Nat.mul_lt_mul_right gp).mp (by rw [qeq,deq];omega)
  have up : u≠0 := by rintro hz;rw [hz,zero_mul] at deq;omega
  have co : u.Coprime t := Nat.gcd_div_gcd_div_gcd_of_pos_left mp
  have two : 2≤t := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr up) ut)
  refine ⟨g,t,u,by exact_mod_cast gp,by exact_mod_cast two,?_,?_,co.isCoprime⟩
  · rw [← qe];exact_mod_cast (by rw [mul_comm,qeq] : n=g*t)
  · rw [← de];exact_mod_cast (by rw [mul_comm,deq] : m=g*u)

theorem coset_formula {g t : ℤ} (gp : 0<g) (tp : 0<t) {s : ℤ}
    (sl : 0≤s) (su : s<g) (z : ℤ) :
    (s+g*z)%(g*t)=s+g*(z%t) := by
  have zm := Int.emod_add_mul_ediv z t
  have zl := Int.emod_nonneg z tp.ne'
  have zu := Int.emod_lt_of_pos z tp
  have eq : s+g*z = (s+g*(z%t))+(g*t)*(z/t) := by linear_combination -g*zm
  have mul := mul_le_mul_of_nonneg_left (show z%t≤t-1 by omega) gp.le
  rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt
    (by nlinarith only [sl,mul_nonneg gp.le zl]) (by nlinarith only [su,mul])]

private theorem orbit_formula {q d g t u : ℤ} (gp : 0<g) (tp : 0<t)
    (qp : q=g*t) (dp : d=g*u) (a j : ℤ) :
    (a+j*d)%q = a%g + g*((a/g+j*u)%t) := by
  have eq : a+j*d = a%g+g*(a/g+j*u) := by
    rw [dp];linear_combination -(Int.emod_add_mul_ediv a g)
  rw [eq,qp,coset_formula gp tp (Int.emod_nonneg _ gp.ne') (Int.emod_lt_of_pos _ gp)]

private theorem unit_inj {t u : ℤ} (tp : 0<t) (co : IsCoprime u t) (c : ℤ) :
    Set.InjOn (fun j : ℤ => (c+j*u)%t) (Set.Ico 0 t) := by
  rintro i ⟨il,iu⟩ j ⟨jl,ju⟩ eq
  have h := Int.modEq_iff_dvd.mp (show Int.ModEq t (c+i*u) (c+j*u) from eq)
  rw [show c+j*u-(c+i*u)=(j-i)*u by ring] at h
  have z := small_dvd tp (by omega : -t<j-i) (by omega : j-i<t) (co.symm.dvd_of_dvd_mul_right h)
  omega

private theorem orbit_hits {q d g t u : ℤ} (gp : 0<g) (tp : 0<t)
    (qp : q=g*t) (dp : d=g*u) (co : IsCoprime u t) (a : ℤ) {r : ℤ}
    (rl : 0≤r) (ru : r<t) :
    ∃ j : ℤ, 0≤j ∧ j<t ∧ (a+j*d)%q=a%g+g*r := by
  have into : Set.MapsTo (fun j : ℤ => (a/g+j*u)%t) (Set.Ico 0 t) (Set.Ico 0 t) :=
    fun j _ => ⟨Int.emod_nonneg _ tp.ne',Int.emod_lt_of_pos _ tp⟩
  obtain ⟨j,hj,eq⟩ := onto_interval into (unit_inj tp co (a/g)) (show r∈Set.Ico 0 t from ⟨rl,ru⟩)
  change (a/g+j*u)%t=r at eq
  exact ⟨j,hj.1,hj.2,by rw [orbit_formula gp tp qp dp,eq]⟩

private theorem inject_before_repeat {q d g t u k : ℤ} (gp : 0<g) (tp : 0<t)
    (qp : q=g*t) (dp : d=g*u) (co : IsCoprime u t) (short : k≤t) (a : ℤ) :
    Set.InjOn (fun j : ℤ => (a+j*d)%q) (Set.Ico 0 k) := by
  rintro i ⟨il,iu⟩ j ⟨jl,ju⟩ eq
  change (a+i*d)%q=(a+j*d)%q at eq
  rw [orbit_formula gp tp qp dp,orbit_formula gp tp qp dp] at eq
  have equal := mul_left_cancel₀ gp.ne' (add_left_cancel eq)
  exact unit_inj tp co (a/g) ⟨il,by omega⟩ ⟨jl,by omega⟩ equal

/-- The modulus is q=b·l and l is the smallest divisor at least two. -/
structure LeastFactor (q l b : ℤ) : Prop where
  factor : 2≤l
  blocks : 0<b
  product : q=b*l
  least : ∀ z : ℤ, 2≤z → z ∣ q → l≤z

theorem canonical {n : ℕ} (hn : 2≤n) :
    LeastFactor (n:ℤ) (n.minFac:ℤ) ((n/n.minFac:ℕ):ℤ) := by
  have l := (Nat.minFac_prime (show n≠1 by omega)).two_le
  have qr := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have b : 0<n/n.minFac := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_mul] at qr
    omega
  refine ⟨by exact_mod_cast l,by exact_mod_cast b,by exact_mod_cast qr.symm,?_⟩
  intro z z2 zd
  have zi := Int.toNat_of_nonneg (show 0≤z by omega)
  rw [← zi] at zd ⊢
  exact_mod_cast Nat.minFac_le_of_dvd (show 2≤z.toNat by omega) (by exact_mod_cast zd)

private theorem complementary_bound {q l b g t : ℤ} (fac : LeastFactor q l b)
    (gp : 0<g) (t2 : 2≤t) (qp : q=g*t) : l≤t ∧ g≤b := by
  have le := fac.least t t2 ⟨g,by rw [qp,mul_comm]⟩
  refine ⟨le,?_⟩
  by_contra! more
  have strict := mul_lt_mul_of_pos_right more (by have := fac.factor;omega : 0<l)
  have weak := mul_le_mul_of_nonneg_left le gp.le
  linarith only [strict,weak,qp,fac.product]

private theorem coset_in_copies {q k h g t s : ℤ} {D : Set ℤ}
    (gp : 0<g) (tp : 0<t) (qp : q=g*t) (sl : 0≤s) (su : s<g) (space : k≤h*t)
    (covers : ∀ v : ℤ, 0≤v → v<t → s+g*v∈D) : ¬RunFree k (Copies q h D) := by
  intro free
  apply free
  refine ⟨s,g,gp,?_⟩
  intro j jl ju
  have endBound := mul_le_mul_of_nonneg_left (show j≤h*t-1 by omega) gp.le
  refine ⟨by nlinarith only [sl,mul_nonneg jl gp.le],?_,?_⟩
  · rw [qp];nlinarith only [endBound,su]
  · rw [qp,mul_comm j g,coset_formula gp tp sl su]
    exact covers _ (Int.emod_nonneg _ tp.ne') (Int.emod_lt_of_pos _ tp)

/-- A single coset of order l forces hl≥k for every fixed q=b·l. -/
private theorem coset_lower {q l b k h : ℤ} (fac : LeastFactor q l b) (hk : 2≤k)
    (test : Test k q h) : k≤h*l := by
  by_contra! few
  let D : Set ℤ := {x | b ∣ x}
  have bp := fac.blocks
  have lp := fac.factor
  have qp := fac.product
  have bq : b<q := by nlinarith only [qp,mul_pos bp (show 0<l-1 by omega)]
  have stable (x : ℤ) : b ∣ x%q ↔ b ∣ x := by
    have div : b ∣ x-x%q := dvd_trans (show b ∣ q from ⟨l,qp⟩) Int.dvd_self_sub_emod
    constructor
    · intro hx
      have := dvd_add div hx
      simpa only [sub_add_cancel] using this
    · intro hx
      have := dvd_sub hx div
      simpa only [sub_sub_cancel] using this
  have plain : RunFree k (Copies q h D) := by
    rintro ⟨a,d,hd,run⟩
    have a0 := run 0 (by omega) (by omega)
    have a1 := run 1 (by omega) (by omega)
    have last := (run (k-1) (by omega) (by omega)).2.1
    have first := a0.1
    simp only [zero_mul,add_zero] at first
    have x0 := a0.2.2
    have x1 := a1.2.2
    change b ∣ (a+0*d)%q at x0
    change b ∣ (a+1*d)%q at x1
    simp only [zero_mul,add_zero,one_mul,stable] at x0 x1
    have bd : b ∣ d := by simpa only [add_sub_cancel_left] using dvd_sub x1 x0
    have ge := Int.le_of_dvd hd bd
    have width := mul_le_mul_of_nonneg_left ge (show 0≤k-1 by omega)
    have small := mul_le_mul_of_nonneg_right (show h*l≤k-1 by omega) bp.le
    rw [qp] at last
    nlinarith only [width,small,last,first]
  apply (test D).1 plain
  refine ⟨0,b,by omega,by omega,bp,bq,?_⟩
  intro j _ _
  change b ∣ (0+j*b)%q
  exact (stable _).2 ⟨j,by ring⟩

/-- Above q−b every nonconstant modular run contains an entire coset
of some size t≥l. The ambient modulus is q=g·t. -/
theorem long_coset {q l b k a d : ℤ} {D : Set ℤ} (fac : LeastFactor q l b)
    (long : q-b<k) (hd : 0<d) (du : d<q)
    (run : ∀ j : ℤ, 0≤j → j<k → (a+j*d)%q∈D) :
    ∃ g t s : ℤ, 0<g ∧ l≤t ∧ q=g*t ∧ 0≤s ∧ s<g ∧
      ∀ v : ℤ, 0≤v → v<t → s+g*v∈D := by
  have lp := fac.factor
  have bp := fac.blocks
  have qp := fac.product
  obtain ⟨g,t,u,gp,tt,order,step,co⟩ := decompose hd du
  obtain ⟨lt',_⟩ := complementary_bound fac gp tt order
  by_cases full : t≤k
  · refine ⟨g,t,a%g,gp,lt',order,Int.emod_nonneg a gp.ne',Int.emod_lt_of_pos a gp,?_⟩
    intro v vl vu
    obtain ⟨j,jl,ju,eq⟩ := orbit_hits gp (by omega) order step co a vl vu
    exact eq ▸ run j jl (by omega)
  · have one : g=1 := by
      by_contra ne
      have rev : q=t*g := by rw [order,mul_comm]
      obtain ⟨_,lim⟩ := complementary_bound fac (by omega : 0<t) (by omega : 2≤g) rev
      have twice := mul_le_mul_of_nonneg_left lp bp.le
      omega
    rw [one,one_mul] at order step
    rw [← order,← step] at co
    have div : l ∣ q := ⟨b,by rw [qp,mul_comm]⟩
    have subco := co.of_isCoprime_of_dvd_right div
    refine ⟨b,l,a%b,bp,le_rfl,qp,Int.emod_nonneg a bp.ne',Int.emod_lt_of_pos a bp,?_⟩
    intro v vl vu
    obtain ⟨j,jl,ju,eq⟩ := orbit_hits (d:=b*d) bp (by omega) qp rfl subco a vl vu
    have last := mul_le_mul_of_nonneg_left (show j≤l-1 by omega) bp.le
    have member := run (b*j) (mul_nonneg bp.le jl) (by nlinarith only [last,qp,long])
    rw [show a+j*(b*d)=a+(b*j)*d by ring] at eq
    exact eq ▸ member


/-- As soon as k>q−b, any modular obstruction contains a full congruence
class with at least l sites. Those sites give an integer progression of
length k in h copies whenever hl≥k. -/
theorem exact_long {q l b k h : ℤ} (fac : LeastFactor q l b) (hk : 2≤k)
    (hh : 0<h) (long : q-b<k) : Test k q h ↔ h<k ∧ k≤h*l := by
  have lp : 2≤l := fac.factor
  have bp := fac.blocks
  have qp := fac.product
  have q2 : 2≤q := by nlinarith only [qp,lp,bp,mul_nonneg (show 0≤b-1 by omega) (show 0≤l by omega)]
  constructor
  · intro test
    exact ⟨by by_contra! many;exact no_vertical_test hk q2 many test,coset_lower fac hk test⟩
  · rintro ⟨proper,space⟩ D
    refine ⟨?_,short_of_cyclic hk (by omega) proper⟩
    intro plain
    rintro ⟨a,d,_,_,hd,du,run⟩
    obtain ⟨g,t,s,gp,lt',order,sl,su,covers⟩ := long_coset fac long hd du run
    have room := mul_le_mul_of_nonneg_left lt' hh.le
    exact coset_in_copies gp (by omega) order sl su (by omega : k≤h*t) covers plain

private theorem doubled_nonzero {q d : ℤ} (odd : Odd q) (hd : 0<d) (du : d<q) :
    (2*d)%q ≠ 0 := by
  intro zero
  obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero zero
  have qp : 0<q := by omega
  have pos : 0<u := by
    by_contra! neg
    have := mul_nonpos_of_nonneg_of_nonpos qp.le neg
    omega
  have below : u<2 := by
    by_contra! high
    have := mul_le_mul_of_nonneg_left high qp.le
    omega
  rw [show u=1 by omega,mul_one] at hu
  obtain ⟨z,hz⟩ := odd
  omega

/-- In the short range, a complete orbit inside [0,k) would reach a residue
at least q−g, where g=q/t≤b. Every doubled progression in the initial
interval is therefore injective. -/
theorem exact_short_odd {q l b k h : ℤ} (fac : LeastFactor q l b) (odd : Odd q)
    (hk : 2≤k) (hh : 0<h) (short : k≤q-b) (gap : k+2≤q) :
    Test k q h ↔ h<k ∧ k≤2*h := by
  constructor
  · intro test
    constructor
    · by_contra! many
      exact no_vertical_test hk (by omega) many test
    · by_contra! few
      have plain : RunFree k (Copies q h (doubledDigits k q)) := by
        apply doubled_free hk gap few
        intro a d hd du into
        have nz := doubled_nonzero odd hd du
        refine ⟨nz,?_⟩
        let e := (2*d)%q
        have ep : 0<e := lt_of_le_of_ne (Int.emod_nonneg _ (by omega : q≠0)) (Ne.symm nz)
        have eu : e<q := Int.emod_lt_of_pos _ (by omega)
        obtain ⟨g,t,u,gp,tt,order,step,co⟩ := decompose ep eu
        have funcs : (fun j : ℤ => (2*a+j*(2*d))%q)=(fun j : ℤ => (2*a+j*e)%q) := by
          funext j;dsimp [e];rw [Int.add_emod,Int.add_emod (2*a) (j*((2*d)%q))]
          simp [Int.mul_emod]
        rw [funcs] at into ⊢
        by_cases tiny : k≤t
        · exact inject_before_repeat gp (by omega) order step co tiny _
        · obtain ⟨_,gb⟩ := complementary_bound fac gp tt order
          obtain ⟨j,jl,ju,eq⟩ := orbit_hits (r:=t-1) gp (by omega) order step co (2*a)
            (by omega) (by omega)
          have mem := (into (show j∈Set.Ico 0 k from ⟨jl,by omega⟩)).2
          change (2*a+j*e)%q<k at mem
          rw [eq] at mem
          have al := Int.emod_nonneg (2*a) gp.ne'
          exfalso
          nlinarith only [al,mem,short,gb,order]
      have cyclic := (test _).1 plain
      obtain ⟨v,eq⟩ := odd
      rw [eq] at cyclic
      exact doubled_cycle hk (by omega) cyclic
  · rintro ⟨proper,enough⟩ D
    exact copies_test (by omega) hh proper enough D

theorem exact_even {b k h : ℤ} (bp : 0<b) (hk : 2≤k) (hh : 0<h) :
    Test k (2*b) h ↔ h<k ∧ k≤2*h := by
  have fac : LeastFactor (2*b) 2 b := ⟨by decide,bp,by ring,fun z hz _ => hz⟩
  constructor
  · intro test
    have lower := coset_lower fac hk test
    exact ⟨by by_contra! many;exact no_vertical_test hk (by omega) many test,by omega⟩
  · rintro ⟨proper,enough⟩ D
    exact copies_test (by omega) hh proper enough D

private theorem exact_one {k h : ℤ} (hk : 2≤k) : Test k 1 h ↔ h<k := by
  have trivialCycle (D : Set ℤ) : CyclicFree k 1 D := by
    rintro ⟨a,d,_,_,hd,du,_⟩
    omega
  constructor
  · intro test
    by_contra! many
    apply (test Set.univ).2 (trivialCycle _)
    refine ⟨0,1,by decide,?_⟩
    intro j jl ju
    exact ⟨by simpa using jl,by simpa using (show j<h by omega),Set.mem_univ _⟩
  · intro proper D
    exact ⟨fun _ => trivialCycle _,short_of_cyclic hk (by decide) proper⟩

/-- The lower bound on the number of copies at fixed modulus n. -/
def Adequate (n : ℕ) (k h : ℤ) : Prop :=
  if n=1 then True
  else if n.Prime ∧ k+1=(n:ℤ) ∧ 2<k then 2≤h
  else if (n:ℤ)-((n/n.minFac:ℕ):ℤ)<k then k≤h*(n.minFac:ℤ)
  else k≤2*h

/-- For each positive modulus and length at least two, these are exactly
the copy counts for which the ordinary and cyclic tests agree on all digits. -/
theorem all_moduli (n : ℕ) (hn : 0<n) {k h : ℤ} (hk : 2≤k) (hh : 0<h) :
    Test k (n:ℤ) h ↔ h<k ∧ Adequate n k h := by
  by_cases one : n=1
  · subst n
    simpa [Adequate] using (exact_one (h:=h) hk)
  by_cases prime : n.Prime
  · rw [prime_test_iff n prime hk hh]
    simp only [Adequate,if_neg one,prime,true_and,prime.minFac_eq,Nat.div_self prime.pos,
      Nat.cast_one]
    by_cases long : (n:ℤ)≤k
    · have other : ¬(k+1=(n:ℤ) ∧ 2<k) := by omega
      rw [if_pos long,if_neg other,if_pos (show (n:ℤ)-1<k by omega)]
    · rw [if_neg long,if_neg (show ¬((n:ℤ)-1<k) by omega)]
  · have fac := canonical (show 2≤n by omega)
    have blocks := fac.blocks
    have two : 2≤((n/n.minFac:ℕ):ℤ) := by
      by_contra! tiny
      have eq := fac.product
      rw [show ((n/n.minFac:ℕ):ℤ)=1 by omega,one_mul] at eq
      have natEq : n=n.minFac := by exact_mod_cast eq
      exact prime (natEq ▸ Nat.minFac_prime one)
    simp only [Adequate,if_neg one,prime,false_and,if_false]
    by_cases long : (n:ℤ)-((n/n.minFac:ℕ):ℤ)<k
    · rw [if_pos long]
      exact exact_long fac hk hh long
    · rw [if_neg long]
      by_cases even : (n:ℤ)%2=0
      · have eq : (n:ℤ)=2*((n:ℤ)/2) := by omega
        rw [eq]
        exact exact_even (by omega) hk hh
      · exact exact_short_odd fac ⟨(n:ℤ)/2,by omega⟩ hk hh (by omega) (by omega)

#print axioms all_moduli
#print axioms exact_long
#print axioms exact_short_odd
#print axioms exact_even

end Erdos142Moduli
