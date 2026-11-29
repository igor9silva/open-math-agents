import CrivoHarmonicoFatorial

/-! Compress the possible steps by removing their common part with a fixed
factorial. There are arbitrarily few representative groups relative to p. -/
namespace Erdos142GroupedSteps
open Finset Erdos142FactorialSieve
set_option maxHeartbeats 1700000

def common (d Q : ℕ) := d.gcd Q
def rep (d Q : ℕ) := d/common d Q
def groups (p Q : ℕ) := (Icc 1 (p-1)).image (fun d => rep d Q)

theorem recovery {d Q : ℕ} : rep d Q * common d Q=d :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left d Q)

theorem common_dvd (d Q : ℕ) : common d Q ∣ Q := Nat.gcd_dvd_right d Q

theorem representative_small {p d Q : ℕ} (low : 1 ≤ d) (high : d < p) :
    1 ≤ rep d Q ∧ rep d Q < p := by
  have hd := Nat.gcd_pos_of_pos_left Q low
  have hm := Nat.gcd_le_left Q low
  exact ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa [common] using hm),
    (Nat.div_le_self d (common d Q)).trans_lt high⟩

theorem compressed {p L M : ℕ} (hL : 0 < L) :
    (groups p (L*M).factorial).card ≤ p/L+1 + M.factorial.totient*(p/M.factorial+1) := by
  classical
  let Q := (L*M).factorial
  let B := (range p).filter fun x => M.factorial.Coprime x
  have inside : groups p Q ⊆ range (p/L+1) ∪ B := by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    have dp : d < p := by omega
    have small := representative_small (Q:=Q) lo dp
    let g := common d Q
    have reconstruct : rep d Q*g=d := recovery
    have gp : 0 < g := Nat.gcd_pos_of_pos_left Q lo
    by_cases large : L ≤ g
    · apply mem_union_left
      apply mem_range.mpr
      have bound := (Nat.mul_le_mul_left (rep d Q) large).trans_eq reconstruct
      have le : rep d Q ≤ p/L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
      omega
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_range.mpr small.2,?_⟩
      by_contra no
      obtain ⟨ℓ,prime,fac,div⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
      have atMost := prime.dvd_factorial.mp fac
      have gm : g*ℓ ≤ L*M := Nat.mul_le_mul (by omega) atMost
      have inQ : g*ℓ ∣ Q := Nat.dvd_factorial (Nat.mul_pos gp prime.pos) gm
      obtain ⟨v,hv⟩ := div
      have inD : g*ℓ ∣ d := ⟨v,by rw [←reconstruct,hv]; ring⟩
      have both : g*ℓ ∣ g := Nat.dvd_gcd inD inQ
      have upper := Nat.le_of_dvd gp both
      have exceeds := Nat.mul_lt_mul_of_pos_left prime.one_lt gp
      omega
  have mass := (card_le_card inside).trans (card_union_le _ _)
  have cop : B.card ≤ M.factorial.totient*(p/M.factorial+1) := by
    simpa [B] using Nat.Ico_filter_coprime_le (a:=M.factorial) 0 p M.factorial_pos.ne'
  rw [card_range] at mass
  dsimp [Q] at mass
  omega

theorem few_groups {δ : ℝ} (pos : 0 < δ) : ∃ Q : ℕ,0 < Q ∧ ∃ P : ℕ,∀ p ≥ P,
    ((groups p Q).card:ℝ) ≤ δ*p := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4/δ)
  have Lp : 0 < L := by
    have realPos : 0 < (L:ℝ) := (show (0:ℝ)<4/δ by positivity).trans hL
    exact_mod_cast realPos
  have large := (div_lt_iff₀ pos).mp hL
  obtain ⟨M,_,small⟩ := small_fraction (δ:=δ/4) (by positivity)
  let F := M.factorial
  have fp : 0 < (F:ℝ) := by exact_mod_cast M.factorial_pos
  have frac := (div_lt_iff₀ fp).mp small
  change (F.totient:ℝ) < δ/4*F at frac
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((F.totient:ℝ)+1)/δ)
  refine ⟨(L*M).factorial,Nat.factorial_pos _,P,fun p hp => ?_⟩
  have count : ((groups p (L*M).factorial).card:ℝ) ≤ (p/L:ℕ)+1+(F.totient:ℝ)*((p/F:ℕ)+1) := by
    exact_mod_cast compressed (p:=p) (M:=M) Lp
  have qL : ((p/L:ℕ):ℝ)*L ≤ p := by exact_mod_cast Nat.div_mul_le_self p L
  have qF : ((p/F:ℕ):ℝ)*F ≤ p := by exact_mod_cast Nat.div_mul_le_self p F
  have left := mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg (p/L))
  have right := mul_le_mul_of_nonneg_right frac.le (Nat.cast_nonneg (p/F))
  have pLarge := (div_lt_iff₀ pos).mp hP
  have grow := mul_le_mul_of_nonneg_right (show (P:ℝ) ≤ p by exact_mod_cast hp) pos.le
  have lcap := mul_le_mul_of_nonneg_right qL pos.le
  have rcap := mul_le_mul_of_nonneg_right qF pos.le
  nlinarith only [count,left,right,pLarge,grow,lcap,rcap]

#print axioms compressed
#print axioms few_groups
end Erdos142GroupedSteps
