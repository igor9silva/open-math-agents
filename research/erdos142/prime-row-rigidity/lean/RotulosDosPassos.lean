import MultiploDeUmGrupo
import RepresentantesAdaptativos
import ContagemPorUltimoRepresentante

/-! Assemble the small-prime reservoir and all dyadic replacements for
one step. The same label works for every occurrence of a representative,
including repeated prime factors. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2600000

def seed (L : ℕ) := reservoir (L/2048)
def roughPart (L d : ℕ) := d/(d.gcd (seed L))
def stretchBound (L : ℕ) := 2^(2*(L/64))
noncomputable def replacement (p L d : ℕ) :=
  let qs:=(roughPart L d).primeFactorsList
  (qs.map (factorLabel p L qs.length)).prod
noncomputable def adaptiveLabel (p L d : ℕ) :=
  if d∈exceptional (p-1) (L/2048) then d else seed L*replacement p L d

theorem seed_bound (L : ℕ) : seed L ≤ 2^(L/64) := by
  apply (reservoir_binary _).trans
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  have lim:=Nat.div_mul_le_self L 2048
  omega

theorem seed_unit {p L : ℕ} (prime : p.Prime) (small : L/2048 < p) : ¬p∣seed L := by
  intro dv
  have one:=prime.dvd_of_dvd_pow dv
  exact small.not_ge (prime.dvd_factorial.mp (one.trans (Nat.lcmUpto_dvd_factorial _)))

theorem rough_factor {p L d q : ℕ} (hd : d∈steps p)
    (good : d∉exceptional (p-1) (L/2048)) (mem : q∈(roughPart L d).primeFactorsList) :
    q∈shell p L q.log2 := by
  have bounds:=mem_Icc.mp hd
  have dpos : 0 < d := by omega
  have qprime:=Nat.prime_of_mem_primeFactorsList mem
  have low:=remainder_is_rough dpos bounds.2 good qprime (Nat.dvd_of_mem_primeFactorsList mem)
  have high:=(Nat.le_of_mem_primeFactorsList mem).trans (Nat.div_le_self d (d.gcd (seed L)))
  apply shell_of_prime qprime (by have:=qprime.pos;omega) low

theorem replacements {p L k : ℕ} (kp : 0 < k) (qs : List ℕ)
    (good : ∀ q∈qs,q∈shell p L q.log2) :
    ∃ b,(qs.map (factorLabel p L k)).prod=qs.prod*b ∧ b ≤ (2^((L/64)/k))^qs.length := by
  induction qs with
  | nil => exact ⟨1,by simp,by simp⟩
  | cons q tail ih =>
    obtain ⟨c,eq,lim⟩:=factor_stretch kp (good q List.mem_cons_self)
    obtain ⟨b,eb,bl⟩:=ih (fun t ht => good t (List.mem_cons_of_mem q ht))
    refine ⟨c*b,?_,?_⟩
    · simp only [List.map_cons,List.prod_cons,eq,eb];ring
    · simpa [pow_succ',List.length_cons] using Nat.mul_le_mul lim bl

theorem replacement_unit (p L k : ℕ) (prime : p.Prime) (qs : List ℕ) :
    ¬p∣(qs.map (factorLabel p L k)).prod := by
  induction qs with
  | nil => simpa using prime.not_dvd_one
  | cons q qs ih =>
    simp only [List.map_cons,List.prod_cons,prime.dvd_mul];exact not_or.mpr ⟨factor_unit prime L k q,ih⟩

theorem actual_grouping {p L : ℕ} (prime : p.Prime) (small : L/2048 < p) :
    Grouping p (stretchBound L) (adaptiveLabel p L) := by
  have cap (d : ℕ) (hd : d∈steps p) (good : d∉exceptional (p-1) (L/2048)) :
      ∃ z,adaptiveLabel p L d=d*z ∧ z ≤ stretchBound L := by
    let g:=d.gcd (seed L)
    let u:=roughPart L d
    let qs:=u.primeFactorsList
    have dpos : 0 < d := by have:= (mem_Icc.mp hd).1;omega
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ dpos
    have up : 0 < u := Nat.div_gcd_pos_of_pos_left _ dpos
    have factor : qs.prod=u := Nat.prod_primeFactorsList up.ne'
    have prod : ∃ b,replacement p L d=u*b ∧ b ≤ 2^(L/64) := by
      by_cases zero : qs.length=0
      · have nil : qs=[] := List.length_eq_zero_iff.mp zero
        have yes : u=1 := by rw [←factor,nil];rfl
        refine ⟨1,?_,Nat.one_le_two_pow⟩
        change (qs.map _).prod=u*1;rw [nil,yes];rfl
      obtain ⟨b,eq,lim⟩:=replacements (p:=p) (L:=L) (k:=qs.length) (by omega) qs (fun q hq => rough_factor hd good hq)
      rw [←pow_mul] at lim
      exact ⟨b,factor ▸ eq,lim.trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..))⟩
    obtain ⟨b,eq,lim⟩:=prod
    have removed : g*(seed L/g)=seed L := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    have orig : g*u=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    refine ⟨(seed L/g)*b,?_,?_⟩
    · rw [adaptiveLabel,if_neg good,eq,←orig]
      calc
        _ = (g*(seed L/g))*(u*b) := congrArg (·*(u*b)) removed.symm
        _ = _ := by ring
    · have bound:=Nat.mul_le_mul ((Nat.div_le_self (seed L) g).trans (seed_bound L)) lim
      simpa [stretchBound,two_mul,pow_add] using bound
  constructor
  · intro d hd
    by_cases bad : d∈exceptional (p-1) (L/2048)
    · simp [adaptiveLabel,bad]
    obtain ⟨z,eq,_⟩:=cap d hd bad;exact ⟨z,eq⟩
  · intro d hd
    apply Nat.pos_of_ne_zero;intro zero
    have dv:=Nat.dvd_of_mod_eq_zero zero
    by_cases bad : d∈exceptional (p-1) (L/2048)
    · rw [adaptiveLabel,if_pos bad] at dv
      have db:=mem_Icc.mp hd
      have lower:=Nat.le_of_dvd (by omega : 0 < d) dv
      have pp:=prime.pos;omega
    rw [adaptiveLabel,if_neg bad] at dv
    exact (prime.dvd_mul.mp dv).elim (seed_unit prime small)
      (replacement_unit p L _ prime (roughPart L d).primeFactorsList)
  · intro d hd
    have dp : 0 < d := by have:=(mem_Icc.mp hd).1;omega
    by_cases bad : d∈exceptional (p-1) (L/2048)
    · simpa [adaptiveLabel,bad,Nat.div_self dp,stretchBound] using (Nat.one_le_two_pow (n:=2*(L/64)))
    obtain ⟨z,eq,lim⟩:=cap d hd bad
    simpa [eq,Nat.mul_div_cancel_left _ dp] using lim

#print axioms actual_grouping
end Erdos142Adaptive
