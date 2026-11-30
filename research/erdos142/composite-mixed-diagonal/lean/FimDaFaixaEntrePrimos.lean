import PenultimaCorEntrePrimos
import InverteAsLinhasMistas

/-! Extend the regular formula up to the penultimate mixed threshold,
where the step-p obstruction makes the formula overestimate by one. -/
namespace Erdos142OrderedSites
open Erdos142Seven Erdos142MixedPlateau Erdos142Adjacent
set_option maxHeartbeats 1500000

theorem end_of_profile {p m d : ℕ} (pr : p.Prime) (odd : Odd p) (m2 : 2 ≤ m) (mp : 2*m ≤ p+1)
    (d2 : 2 ≤ d) (dc : d+1 ≤ p+m-2) (cover : CoveredAbove p (p+m) d) (price : m*(3*d+1) ≤ p+m) :
    let k:=p+m
    let T:=(k-1)*p
    w₂ k (k-1)=T+2 ∧ (∀ n,(d+1)*p+2*m ≤ n → n ≤ T+1 → r k n=n-(n-2*m)/p) ∧
    r k (T+2)+1=(T+2)-((T+2)-2*m)/p := by
  let k:=p+m
  let c:=k-2
  let T:=(k-1)*p
  change w₂ k (k-1)=T+2 ∧ (∀ n,(d+1)*p+2*m ≤ n → n ≤ T+1 → r k n=n-(n-2*m)/p) ∧
    r k (T+2)+1=(T+2)-(T+2-2*m)/p
  have k2 : 1 < k := by dsimp only [k];omega
  have pp:=pr.pos
  have comp : c+1=k-1 := by dsimp only [c,k];omega
  have cc : c+2=k := by dsimp only [c,k];omega
  have two : w₂ k (k-1)=T+2 := penultimate_exact pr odd m2 (by omega) d2 (by omega) cover price
  have pay (b : ℕ) : Enough p m d b := Or.inr
    ⟨(Nat.mul_le_mul_left m (show 2*d+1 ≤ 3*d+1 by omega)).trans price,by omega⟩
  have rows (b : ℕ) (lo : d+1 ≤ b) (hi : b ≤ c) : w₂ k b=b*p+2*m :=
    (prime_gap_row_with pr m2 mp d2 (by omega) (by dsimp only [c,k] at *;omega) cover (pay b)).1
  have endEq : T=c*p+p := by dsimp only [T];rw [←comp,Nat.succ_mul]
  have expensive (n : ℕ) (lower : c*p+2*m ≤ n) (upper : n ≤ T+2) : (n-2*m)/p=c := by
    apply Nat.le_antisymm
    · have lt : (n-2*m)/p < c+1 := (Nat.div_lt_iff_lt_mul pp).mpr (by rw [Nat.succ_mul c p];omega)
      omega
    · exact (Nat.le_div_iff_mul_le pp).mpr (by omega)
  refine ⟨two,?_,?_⟩
  · intro n lo hi
    by_cases early : n < c*p+2*m
    · exact formula_between_thresholds (k:=k) k2 pp rows lo early
    have quot:=expensive n (by omega) (by omega)
    rw [quot]
    have low:=(threshold (k:=k) (c:=c) (n:=n) k2).mp ((rows c dc le_rfl).trans_le (by omega))
    have high : holes k n < c+1 := by
      by_contra! wrong
      have miss:=(threshold (k:=k) k2).mpr wrong
      rw [comp,two] at miss;omega
    have cap:=Erdos142ScaleLoss.interval_cap k n
    unfold holes at low high;omega
  · have at_:=exact_holes (k:=k) k2 (k-1)
    rw [two] at at_
    have cap:=Erdos142ScaleLoss.interval_cap k (T+2)
    have hold:=expensive (T+2) (by omega) (by omega)
    change r k (T+2)+1=T+2-(T+2-2*m)/p
    unfold holes at at_
    rw [hold];omega

theorem penultimate_in_prime_gap {p m : ℕ} (pr : p.Prime) (m2 : 2 ≤ m) (run : composite_run p m)
    (room : 4*m ≤ (p+m).sqrt) :
    w₂ (p+m) (p+m-1)=(p+m-1)*p+2 ∧
    ∀ n,((p+m).sqrt+1)*p+2*m ≤ n → n ≤ (p+m-1)*p+1 →
      r (p+m) n=n-(n-2*m)/p := by
  let d:=(p+m).sqrt
  have sq : d*d ≤ p+m := Nat.sqrt_le _
  have low : 4*m ≤ d := room
  have main:=(Nat.mul_le_mul_right d low).trans sq
  have dp : 2 ≤ d := by omega
  have mM:=Nat.mul_le_mul_left m (show 1 ≤ d by omega)
  rw [Nat.mul_one] at mM
  have prc : m*(3*d+1) ≤ p+m := by nlinarith only [main,mM]
  have three:=(Nat.mul_le_mul_right d (show 3 ≤ d by omega)).trans sq
  have mp : 2*m ≤ p+1 := by omega
  have odd:=pr.odd_of_ne_two (by omega)
  have h:=end_of_profile pr odd m2 mp dp (by omega) (cover_by_sqrt pr run) prc
  exact ⟨h.1,h.2.1⟩

theorem length_46 :
    w₂ 46 45=1937 ∧ (∀ n,178 ≤ n → n ≤ 1936 → r 46 n=n-(n-6)/43) ∧
    r 46 1937+1=1937-(1937-6)/43 := by
  apply end_of_profile (p:=43) (m:=3) (d:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ (by decide)
  intro v low hi
  interval_cases v
  · exact ⟨2,by decide,by decide,by decide⟩
  · exact ⟨3,by decide,by decide,by decide⟩
  · exact ⟨2,by decide,by decide,by decide⟩

#print axioms end_of_profile
#print axioms penultimate_in_prime_gap
#print axioms length_46
end Erdos142OrderedSites
