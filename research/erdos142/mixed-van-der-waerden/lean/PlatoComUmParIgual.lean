import QuedasDeDuasUnidades
import PlatoPelaPrimeiraPosicao

/-! A constant band at the sharp linear scale gives a fully formal
division into a short numerical problem and all primes at least 256. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2000000

theorem maran_forbidden_cover {p A s : ℕ} (prime : p.Prime) (pp : 3 ≤ p) (room : 3*A ≤ p-1)
    (cheapDrop : p+6 ≤ 4*(A-1)) (s1 : 0 < s) (sq : p ≤ s*(s+1)) (length : 2*s+1 ≤ A)
    (impossible : ¬StepCover p A 3) : w₂ p (p+2)=p*(p-1)+3 := by
  apply (fixed_offset prime pp 2).mpr
  change r p (p*(p-1)+3)=(p-1)^2
  apply plateau_of_no_transversal prime
  intro H _ hit budget
  have space : (p-1)*p ≤ (p-1)*p+3 := Nat.le_add_right .. 
  obtain ⟨u,fits,one⟩ := singleton_block prime.pos (by decide : 1 ≤ 3) space hit budget room
  obtain ⟨col,run⟩ := singleton_run_choice one
  have full := (Nat.mul_le_mul_right p fits).trans space
  have tr := run_trace prime.pos full hit run
  obtain ⟨a,aa,pair⟩ := equal_pair prime pp (by simpa only [mul_comm p (p-1)] using space)
    full hit (by omega) run cheapDrop
  have const := flat_propagates tr s1 sq length aa pair
  obtain ⟨cl,cu⟩ := run.columns 0 (by omega)
  exact impossible (band_step_cover prime (by decide) pp (by omega) (by omega) fits cl cu hit budget
    (fun i hi => by rw [←const i hi];exact run_site run hi))

theorem large_pair_geometry {p : ℕ} (hp : 64 ≤ p) :
    ∃ s,0 < s ∧ p ≤ s*(s+1) ∧ 2*s+1 ≤ (p-1)/3 ∧ p+6 ≤ 4*((p-1)/3-1) := by
  let u := p.sqrt
  have big : 8 ≤ u := Nat.le_sqrt'.mpr (by simpa using hp)
  have small : u^2 ≤ p := Nat.sqrt_le' p
  have upper : p < (u+1)^2 := Nat.lt_succ_sqrt' p
  have low := Nat.mul_le_mul_left u big
  have den := rounded_block (j:=3) (by omega : 0 < p) (by decide)
  have score : (2*(u+1)+1)*3 ≤ p-1 := by nlinarith only [big,small,low,show p-1+1=p by omega]
  exact ⟨u+1,by omega,by nlinarith only [upper,Nat.zero_le u],
    (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr score,by omega⟩

theorem maran_256 {p : ℕ} (prime : p.Prime) (hp : 256 ≤ p) : w₂ p (p+2)=p*(p-1)+3 := by
  obtain ⟨s,s1,sq,long,drop⟩ := large_pair_geometry (by omega : 64 ≤ p)
  apply maran_forbidden_cover prime (by omega) (Nat.mul_div_le (p-1) 3) drop s1 sq long
  intro cover
  have pay := step_cover_bits prime.pos (show (p-1)/3 < p by omega) cover
  have bound := rounded_block (j:=3) prime.pos (by decide)
  have high : 8 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr (by simpa using hp)
  have grows (k : ℕ) (hk : 8 ≤ k) : 21*(k+1)+12 < 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ];omega
  have lower := (grows _ high).trans_le (Nat.log2_self_le prime.ne_zero)
  unfold bits at pay;omega

#print axioms maran_256
end Erdos142PrimeRigidity
