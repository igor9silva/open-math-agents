import ContagemDeSubconjuntos
import Mathlib.Data.Nat.PrimeFin

/-! One- and two-point grid incidences for Jordan Pollard's equation (2),
27 November 2026. The shift D*m represents all starts from 1-D*m to n.
The finite family of prime steps may be any subset of the primes up to D.
https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex
-/
namespace Erdos142PollardGrid
open Finset Erdos142Seven Erdos142Counting
open scoped BigOperators
set_option maxHeartbeats 1500000

def grids (P : Finset ℕ) (n D m : ℕ) : Finset (ℕ × ℕ) := P ×ˢ Icc 1 (n+D*m)

def hits (P : Finset ℕ) (D m x : ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ Icc 1 m).image (fun z : ℕ × ℕ => (z.1,x+D*m-z.1*z.2))

theorem mem_hits {P : Finset ℕ} {D m x p b : ℕ} (small : ∀ p ∈ P, p ≤ D) :
    (p,b) ∈ hits P D m x ↔ p ∈ P ∧ ∃ i ∈ Icc 1 m, b+p*i=x+D*m := by
  constructor
  · intro yes
    obtain ⟨⟨t,i⟩,hi,eq⟩ := mem_image.mp yes
    obtain ⟨ht,hi⟩ := mem_product.mp hi
    have same : t=p := congrArg Prod.fst eq
    subst t
    change p ∈ P at ht
    change i ∈ Icc 1 m at hi
    have start : x+D*m-p*i=b := congrArg Prod.snd eq
    have bound := Nat.mul_le_mul (small p ht) (mem_Icc.mp hi).2
    exact ⟨ht,i,hi,by omega⟩
  · rintro ⟨hp,i,hi,eq⟩
    exact mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hp,hi⟩,Prod.ext rfl (by dsimp; omega)⟩

theorem inside {P : Finset ℕ} {D m n x : ℕ} (small : ∀ p ∈ P, p ≤ D) (hx : x ∈ Icc 1 n) :
    hits P D m x ⊆ grids P n D m := by
  rintro ⟨p,b⟩ yes
  obtain ⟨hp,i,hi,eq⟩ := (mem_hits small).mp yes
  have bound := Nat.mul_le_mul (small p hp) (mem_Icc.mp hi).2
  obtain ⟨low,high⟩ := mem_Icc.mp hx
  exact mem_product.mpr ⟨hp,mem_Icc.mpr ⟨by omega,by omega⟩⟩

theorem single {P : Finset ℕ} {D m : ℕ} (small : ∀ p ∈ P, p ≤ D) (pos : ∀ p ∈ P, 0 < p) (x : ℕ) :
    (hits P D m x).card=P.card*m := by
  unfold hits
  rw [card_image_of_injOn,card_product,Nat.card_Icc]
  · simp
  · rintro ⟨p,i⟩ hpi ⟨t,j⟩ htj eq
    obtain ⟨hp,hi⟩ := mem_product.mp hpi
    obtain ⟨ht,hj⟩ := mem_product.mp htj
    have same : p=t := congrArg Prod.fst eq
    subst t
    change p ∈ P at hp
    change i ∈ Icc 1 m at hi
    change j ∈ Icc 1 m at hj
    have start : x+D*m-p*i=x+D*m-p*j := congrArg Prod.snd eq
    have a := Nat.mul_le_mul (small p hp) (mem_Icc.mp hi).2
    have b := Nat.mul_le_mul (small p hp) (mem_Icc.mp hj).2
    have equal : p*i=p*j := by omega
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pos p hp) equal)

theorem prime_divisor_count {d n : ℕ} (pos : 0 < d) (cap : d ≤ n) :
    d.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2^d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := prod_le_prod (fun _ _ => by decide)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ d := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd d)
    _ ≤ n := cap

theorem pair {P : Finset ℕ} {n D m x y : ℕ} (pr : ∀ p ∈ P, p.Prime)
    (small : ∀ p ∈ P, p ≤ D) (xy : x < y) (yn : y ≤ n) :
    ((hits P D m x) ∩ (hits P D m y)).card ≤ m*Nat.log 2 n := by
  let R := P.filter (fun p => p ∣ y-x)
  have cap (p : ℕ) (hp : p ∈ R) : p ≤ D := small p (mem_filter.mp hp).1
  have good (p : ℕ) (hp : p ∈ R) := pr p (mem_filter.mp hp).1
  have sub : hits P D m x ∩ hits P D m y ⊆ hits R D m x := by
    rintro ⟨p,b⟩ mem
    obtain ⟨a,z⟩ := mem_inter.mp mem
    obtain ⟨hp,i,hi,ei⟩ := (mem_hits small).mp a
    obtain ⟨_,j,_,ej⟩ := (mem_hits small).mp z
    have diff : y-x=p*j-p*i := by omega
    have dvd : p ∣ y-x := ⟨j-i,by rw [Nat.mul_sub,diff]⟩
    exact (mem_hits cap).mpr ⟨mem_filter.mpr ⟨hp,dvd⟩,i,hi,ei⟩
  have primeSet : R ⊆ (y-x).primeFactors := fun p hp =>
    (good p hp).mem_primeFactors (mem_filter.mp hp).2 (by omega)
  have nt := prime_divisor_count (by omega : 0 < y-x) (by omega : y-x ≤ n)
  calc
    _ ≤ (hits R D m x).card := card_le_card sub
    _ = R.card*m := single cap (fun p hp => (good p hp).pos) x
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m ((card_le_card primeSet).trans nt)

#print axioms single
#print axioms pair
end Erdos142PollardGrid
