import GradesDiadicas

/-! Prime steps in (2^a, 2^(2a)] give joint incidence O(log n / 2^(2a))
relative to the one-point probability. The higher base in the divisor count
cancels the logarithm in Chebyshev's lower bound for the number of steps. -/
namespace Erdos142LargePrimes
open Finset Filter Real Erdos142PollardGrid Erdos142DyadicGrid
open scoped Nat.Prime BigOperators
set_option maxHeartbeats 1900000

theorem pair_large {P : Finset ℕ} {n D m x y b : ℕ} (hb : 1 < b)
    (pr : ∀ p ∈ P, p.Prime) (low : ∀ p ∈ P, b ≤ p) (small : ∀ p ∈ P, p ≤ D)
    (xy : x < y) (yn : y ≤ n) :
    ((hits P D m x) ∩ (hits P D m y)).card ≤ m*Nat.log b n := by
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
  have nt : R.card ≤ Nat.log b n := by
    apply Nat.le_log_of_pow_le hb
    calc
      b^R.card = ∏ _p ∈ R, b := by simp
      _ ≤ ∏ p ∈ R, p := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => low p (mem_filter.mp hp).1)
      _ ≤ y-x := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset R (y-x).primeFactors id primeSet).trans
        (Nat.prod_primeFactors_dvd _))
      _ ≤ n := by omega
  calc
    _ ≤ (hits R D m x).card := card_le_card sub
    _ = R.card*m := single cap (fun p hp => (good p hp).pos) x
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m nt

def steps (a : ℕ) : Finset ℕ := (2^(2*a):ℕ).primesLE \ (2^a:ℕ).primesLE

theorem mem_steps {a p : ℕ} (hp : p∈steps a) : p.Prime ∧ 2^a<p ∧ p≤2^(2*a) := by
  obtain ⟨good,bad⟩ := mem_sdiff.mp hp
  obtain ⟨cap,pr⟩ := Nat.mem_primesLE.mp good
  exact ⟨pr,lt_of_not_ge (fun h => bad (Nat.mem_primesLE.mpr ⟨h,pr⟩)),cap⟩

private theorem exp_room {a : ℕ} (ha : 8≤a) : 8*a+8≤2^a := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction t with
  | zero => decide
  | succ t ih => rw [show 8+(t+1)=(8+t)+1 by omega,pow_succ]; omega

theorem many_steps {a : ℕ} (ha : 8≤a) : (2:ℝ)^(2*a)≤8*(a:ℝ)*((steps a).card:ℝ) := by
  let x := (2:ℝ)^a
  have az : 0≤(a:ℝ) := Nat.cast_nonneg _
  have xp : 0<x := by dsimp [x]; positivity
  have room : 8*(a:ℝ)+8≤x := by dsimp [x]; exact_mod_cast exp_room ha
  have one : 1<x^2 := by nlinarith only [sq_nonneg (x-1),room,az]
  have eq : (((2^(2*a):ℕ):ℝ))=x^2 := by push_cast; dsimp [x]; rw [←pow_mul,Nat.mul_comm]
  have lg : log (x^2)≤2*(a:ℝ) := by
    simp only [x,log_pow,Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left log_two_bounds.2 az]
  have pad : log (x^2+2)≤2*a+1 := by
    have h := log_le_log (by positivity : 0<x^2+2)
      (by nlinarith only [room,az,sq_nonneg (x-1)] : x^2+2≤2*x^2)
    rw [log_mul (by norm_num) (by positivity)] at h
    linarith only [h,lg,log_two_bounds.2]
  have cheb := Chebyshev.pi_ge' one
  rw [←eq,Nat.floor_natCast,←Nat.primesLE_card_eq_primeCounting] at cheb
  rw [eq] at cheb
  have lower := (div_le_iff₀ (log_pos one)).mp cheb
  have smallSub : (2^a:ℕ).primesLE ⊆ (2^(2*a):ℕ).primesLE :=
    Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega : a≤2*a))
  have smallCount : (2^a:ℕ).primesLE.card ≤ 2^a := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le ..).trans (by simp)
  have diff : (steps a).card+(2^a:ℕ).primesLE.card=(2^(2*a):ℕ).primesLE.card :=
    card_sdiff_add_card_eq_card smallSub
  have diff' : ((steps a).card:ℝ) + ((2^a:ℕ).primesLE.card:ℝ) = ((2^(2*a):ℕ).primesLE.card:ℝ) := by exact_mod_cast diff
  have small' : ((2^a:ℕ).primesLE.card:ℝ) ≤ x := by dsimp [x]; exact_mod_cast smallCount
  have absorb := mul_le_mul_of_nonneg_right room xp.le
  have numerator := mul_le_mul_of_nonneg_left log_two_bounds.1 (sub_nonneg.mpr one.le)
  have denominator := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) (2^(2*a):ℕ).primesLE.card)
  have part := mul_le_mul_of_nonneg_right small' (by positivity : 0≤(a:ℝ))
  have count := congrArg (fun z:ℝ => z*(a:ℝ)) diff'
  have sq : (2:ℝ)^(2*a)=x^2 := by exact_mod_cast eq
  rw [sq]
  nlinarith only [lower,pad,numerator,denominator,absorb,part,count,room,az,xp.le]

theorem exponent_log {a n : ℕ} (ha : 0<a) (hn : 0<n) :
    a*Nat.log (2^a) n≤Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_mul]
  exact Nat.pow_log_le_self _ hn.ne'

#print axioms pair_large
#print axioms many_steps
end Erdos142LargePrimes
