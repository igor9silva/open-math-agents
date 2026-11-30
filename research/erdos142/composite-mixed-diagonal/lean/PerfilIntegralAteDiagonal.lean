import TodasAsCoresEntreDivisorEPrimo
import CoresAteOPrimeiroDivisor
import ConjecturaEExtremosDaDiagonal

/-! The exact initial segment of r_(p+2) through the mixed diagonal for
every odd prime p for which p+2 is composite. -/
namespace Erdos142NearDiagonal
open Erdos142OrderedSites Erdos142MixedPlateau Erdos142OptimizerSearch Erdos142Seven
set_option maxHeartbeats 2000000

theorem threshold_plateau {k n c : ℕ} (k2 : 1 < k) (lo : w₂ k c ≤ n) (hi : n < w₂ k (c+1)) :
    r k n=n-c := by
  have h:=(threshold k2).mp lo
  have l : holes k n < c+1 := by
    by_contra! wrong;exact (Nat.not_lt_of_ge ((threshold k2).mpr wrong)) hi
  have cap:=Erdos142ScaleLoss.interval_cap k n
  unfold holes at h l;omega

theorem initial_profile {k n : ℕ} (k2 : 1 < k) (short : n < k.minFac*(k-1)+1) :
    r k n=n-n/k := by
  let c:=n/k
  let d:=k.minFac
  have d2 : 2 ≤ d := (Nat.minFac_prime (by omega)).two_le
  have part:=congrArg (d*·) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  rw [Nat.mul_add,Nat.mul_one] at part
  change n < d*(k-1)+1 at short
  have cd : c < d := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
  have bought : c*k ≤ n := Nat.div_mul_le_self ..
  have next : n < (c+1)*k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (by change c < c+1;omega)
  apply threshold_plateau (c:=c) k2
  · by_cases zero : c=0
    · rw [zero];exact (threshold k2).mpr (Nat.zero_le _)
    · rw [colors_before_factor (c:=c) k2 (Nat.pos_of_ne_zero zero) cd];exact bought
  · by_cases last_ : c+1=d
    · rw [last_,colors_at_factor k2];exact short
    · rw [colors_before_factor (c:=c+1) k2 (Nat.succ_pos c) (by change c+1 < d;omega)];exact next

theorem factor_range {p : ℕ} (pr : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime) :
    3 ≤ (p+2).minFac ∧ (p+2).minFac < p := by
  let d:=(p+2).minFac
  have d2 : 2 ≤ d := (Nat.minFac_prime (by omega)).two_le
  have div : d∣p+2 := Nat.minFac_dvd _
  obtain ⟨j,pj⟩:=odd
  have low:=pr.two_le
  have three : 3 ≤ d := by
    by_contra! small
    obtain ⟨v,h⟩:=div
    rw [show d=2 by omega] at h;omega
  have sq : d*d ≤ p+2 := by simpa only [d,pow_two] using Nat.minFac_sq_le_self (show 0 < p+2 by omega) comp
  have line:=Nat.mul_le_mul_right d three
  exact ⟨three,by omega⟩

theorem after_factor_profile {p n : ℕ} (pr : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime)
    (start : (p+2).minFac*(p+1)+1 ≤ n) (last_ : n ≤ p*(p+1)+1) :
    r (p+2) n=n-(n-4)/p := by
  let d:=(p+2).minFac
  let c:=(n-4)/p
  obtain ⟨d3,dp⟩:=factor_range pr odd comp
  change 3 ≤ d at d3
  change d < p at dp
  change d*(p+1)+1 ≤ n at start
  have largeN : 4 ≤ n := by
    have t:=Nat.le_mul_of_pos_right d (show 0 < p+1 by omega)
    omega
  have lo : d ≤ c := (Nat.le_div_iff_mul_le pr.pos).mpr (by rw [Nat.mul_succ] at start;omega)
  have spent : c*p ≤ n-4 := Nat.div_mul_le_self ..
  have next : n-4 < (c+1)*p := (Nat.div_lt_iff_lt_mul pr.pos).mp (by change c < c+1;omega)
  have id_ : (p+1)*p=p*(p+1) := Nat.mul_comm ..
  have cp : c ≤ p := by
    by_contra! bad
    have too:=Nat.mul_le_mul_right p (show p+1 ≤ c by omega);omega
  apply threshold_plateau (c:=c) (by omega)
  · by_cases first : c=d
    · rw [first,colors_at_factor (by omega)];simpa only [show p+2-1=p+1 by omega] using start
    · rw [(colors_through_prime pr odd comp (by change d < c;omega) cp).1];omega
  · by_cases final_ : c=p
    · rw [final_,neighboring_mixed_number pr odd comp];omega
    · rw [(colors_through_prime pr odd comp (by change d < c+1;omega) (by omega)).1];omega

def prefixValue (p n : ℕ) : ℕ :=
  if n < (p+2).minFac*(p+1)+1 then n-n/(p+2)
  else if n ≤ p*(p+1)+1 then n-(n-4)/p else p*p+1

theorem complete_prefix {p n : ℕ} (pr : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime)
    (end_ : n ≤ p*(p+1)+3) : r (p+2) n=prefixValue p n := by
  unfold prefixValue
  split_ifs with early upper
  · exact initial_profile (by omega) (by simpa only [show p+2-1=p+1 by omega] using early)
  · exact after_factor_profile pr odd comp (by omega) upper
  · have vals:=composite_extremal_values pr odd comp
    rcases (show n=p*(p+1)+2 ∨ n=p*(p+1)+3 by omega) with rfl|rfl
    · exact vals.2.2.1
    · exact vals.2.2.2

theorem longest_band_at_45 {n : ℕ} (start : 47 ≤ n) (finish : n ≤ 1893) :
    r 45 n=n-(n-4)/43 := by
  have raw:=complete_prefix (p:=43) (n:=n) (by decide) (by decide) (by decide) (by omega)
  unfold prefixValue at raw
  rw [show (43+2:ℕ).minFac=3 by decide +kernel] at raw
  change r 45 n=(if n < 133 then n-n/45 else if n ≤ 1893 then n-(n-4)/43 else 1850) at raw
  split_ifs at raw <;> omega

#print axioms complete_prefix
#print axioms longest_band_at_45
end Erdos142NearDiagonal
