import ConcentracaoEmUmaColuna
import LimiarInferiorDosDivisores
import MaranEquivaleAoPlato

/-! Fixed offsets in prime rows of the mixed van der Waerden table. The
finite obstruction, the explicit threshold, and the final equality are
proofs for arbitrary prime inputs. -/
namespace Erdos142PrimeRigidity
open Finset Filter Erdos142MissingSites Erdos142Seven Erdos142FirstHorizon
open Erdos142MixedPlateau Erdos142PrimePlateau
set_option maxHeartbeats 2300000

theorem transversal_cost {p j t : ℕ} {H : Finset ℕ} (prime : p.Prime) (hj : 1 ≤ j) (jp : j ≤ p)
    (root : p ≤ t*t) (fit : H ⊆ Icc 1 ((p-1)*p+j)) (hit : hits p ((p-1)*p+j) H)
    (budget : H.card ≤ p+j-2) :
    let T := divisorBound (2*p^2)
    p-1 ≤ T*(8*(T+1))^j*(8*j*(t+j+1)+2*j+2) := by
  let R := p-1
  let J := j-1
  let N := R*p+j
  let T := divisorBound (2*p^2)
  let K := 8*(T+1)
  let Q := 8*(t+j+1)
  let W := Q+J+4
  let D := 8*j*(t+j+1)+2*j+2
  have hp := prime.two_le
  have room : R*p ≤ N := by dsimp [N];omega
  have affordable : H.card ≤ R+J := by dsimp only [R,J];omega
  obtain ⟨c,lo,hi,near⟩ := concentration prime (show R=p-1 from rfl) room hit affordable root
  have jj : J+1=j := by dsimp only [J];omega
  rw [jj] at near
  change (missing p H c 0 R).card+W ≤ K^J*(2*W) at near
  obtain ⟨x,hx,cx,keep⟩ := retained_in_column hp jp lo hi hit budget
  have few := away_from_column prime.pos lo hi affordable cx
  have pay := off_column_cost prime (by simpa only [mul_comm p (p-1)] using room) (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 fit hit keep
  have loc : N ≤ 2*p^2 := by
    have m := Nat.mul_le_mul_right p (Nat.sub_le p 1)
    dsimp only [N,R];nlinarith only [m,jp,Nat.le_mul_self p]
  have growth : divisorBound N ≤ T := Finset.sup_mono (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,((mem_Icc.mp hd).2).trans loc⟩)
  have small : (away p x H).card ≤ K^J*(2*W) := by
    have jw : J ≤ W := by dsimp only [W];omega
    omega
  have large : 2*W ≤ K*D := by
    have cap := Nat.mul_le_mul_right Q hj
    have eval : D=j*Q+2*j+2 := by dsimp only [D,Q];ring
    have k8 : 8 ≤ K := by dsimp only [K];omega
    have eight := Nat.mul_le_mul_right D k8
    dsimp only [W,J] at *;omega
  have M : (away p x H).card ≤ K^j*D := by
    calc
      _ ≤ K^J*(2*W) := small
      _ ≤ K^J*(K*D) := Nat.mul_le_mul_left _ large
      _ = K^j*D := by rw [←Nat.mul_assoc,←pow_succ,jj]
  change p-1 ≤ T*K^j*D
  calc
    _ ≤ (away p x H).card*divisorBound N := pay
    _ ≤ (K^j*D)*T := Nat.mul_le_mul M growth
    _ = _ := by ring

theorem plateau_of_no_transversal {p j : ℕ} (prime : p.Prime)
    (no : ∀ H : Finset ℕ,H ⊆ Icc 1 ((p-1)*p+j) → hits p ((p-1)*p+j) H → H.card ≤ p+j-2 → False) :
    r p (p*(p-1)+j)=(p-1)^2 := by
  let N := (p-1)*p+j
  have hp := prime.two_le
  have mono := ProgressionProduct.maxCard_monotone p (show start p ≤ N by dsimp [N,start];omega)
  change r p (start p) ≤ r p N at mono;rw [start_value prime] at mono
  rw [mul_comm p (p-1)];change r p N=(p-1)^2
  apply le_antisymm _ mono
  by_contra! better
  obtain ⟨S,inside,safe,size⟩ := ProgressionProduct.extremizer prime.one_lt N
  let H := Icc 1 N \ S
  have fit : H ⊆ Icc 1 N := sdiff_subset
  have hit : hits p N H := by
    rintro ⟨a,d⟩ ⟨lo,dp,hi⟩
    change 1 ≤ a at lo;change 0 < d at dp;change a+(p-1)*d ≤ N at hi
    by_contra! no
    apply (free_iff prime.one_lt _).mp safe a d dp
    intro i ip
    have within := Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
    by_contra outside
    have loc : a+i*d∈Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
    exact no i ip (mem_sdiff.mpr ⟨loc,outside⟩)
  have part := card_sdiff_add_card_eq_card inside
  change H.card+S.card=(Icc 1 N).card at part
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at part
  change S.card=r p N at size
  have id_ := congrArg ((p-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at id_
  have cheap : H.card ≤ p+j-2 := by dsimp only [N] at part;omega
  exact no H fit hit cheap

/-- Fixed-offset prime plateau, with an elementary explicit threshold. -/
theorem fixed_prime_plateau {p j : ℕ} (prime : p.Prime) (hj : 1 ≤ j)
    (large : 2^(2^(64*(j+1))) ≤ p) : r p (p*(p-1)+j)=(p-1)^2 := by
  have jp : j ≤ p := by
    have a := Nat.lt_two_pow_self (n:=64*(j+1));have b := Nat.lt_two_pow_self (n:=2^(64*(j+1)));omega
  apply plateau_of_no_transversal prime
  intro H fit hit cheap
  have root := (Nat.lt_succ_sqrt p).le
  exact impossible_cost hj large (transversal_cost prime hj jp root fit hit cheap)

/-- Conjecture 4.2 of Maran et al. is the specialization `a = 2`. -/
theorem mixed_fixed_colors {p : ℕ} (prime : p.Prime) (a : ℕ)
    (large : 2^(2^(64*(a+2))) ≤ p) : w₂ p (p+a)=p*(p-1)+a+1 := by
  have hp : 3 ≤ p := by
    have x := Nat.lt_two_pow_self (n:=64*(a+2));have y := Nat.lt_two_pow_self (n:=2^(64*(a+2)));omega
  apply (fixed_offset prime hp a).mpr
  simpa only [Nat.add_assoc] using (fixed_prime_plateau (j:=a+1) prime (by omega) large)

theorem tower_from_logs {p u : ℕ} (prime : p.Prime) (le : u ≤ p.log2.log2) : 2^(2^u) ≤ p := by
  have logpos : 1 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr (by simpa using prime.two_le)
  exact (Nat.le_log2 prime.ne_zero).mp ((Nat.le_log2 (by omega)).mp le)

theorem mixed_fixed_colors_log {p : ℕ} (prime : p.Prime) (a : ℕ) (le : 64*(a+2) ≤ p.log2.log2) :
    w₂ p (p+a)=p*(p-1)+a+1 := mixed_fixed_colors prime a (tower_from_logs prime le)

/-- The integer double logarithm condition is equivalent to p ≥ 2^(2^256). -/
theorem maran_conjecture_large_prime {p : ℕ} (prime : p.Prime) (large : 256 ≤ p.log2.log2) :
    w₂ p (p+2)=p*(p-1)+3 := mixed_fixed_colors_log prime 2 large

theorem lower_loglog_wait {p : ℕ} (prime : p.Prime) (large : 128 ≤ p.log2.log2) :
    p.log2.log2/64 ≤ firstFailure p-p*(p-1) := by
  let j := p.log2.log2/64-1
  have hj : 1 ≤ j := by dsimp only [j];omega
  have fits : 64*(j+1) ≤ p.log2.log2 := by dsimp only [j];omega
  have plateau := fixed_prime_plateau prime hj (tower_from_logs prime fits)
  have hp : 3 ≤ p := by have := Nat.log2_le_self p;have := Nat.log2_le_self p.log2;omega
  have start_ : start p ≤ p*(p-1)+j := by dsimp [start];rw [mul_comm (p-1) p];omega
  have criterion := plateau_anywhere prime hp start_
  dsimp only [j] at *;omega

/-- The distance from the prime-grid endpoint to the first incompatible
prefix diverges along the primes. -/
theorem prime_wait_diverges :
    Tendsto (fun p : ℕ => firstFailure p-p*(p-1)) (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) atTop := by
  apply tendsto_atTop.mpr
  intro a;apply eventually_inf_principal.mpr
  refine eventually_atTop.mpr ⟨2^(2^(64*((a+1)+1))),fun p large prime => ?_⟩
  have hp : 3 ≤ p := by
    have x := Nat.lt_two_pow_self (n:=64*((a+1)+1));have y := Nat.lt_two_pow_self (n:=2^(64*((a+1)+1)));omega
  have plateau := fixed_prime_plateau prime (show 1 ≤ a+1 by omega) large
  have start_ : start p ≤ p*(p-1)+(a+1) := by dsimp [start];rw [mul_comm (p-1) p];omega
  have criterion := plateau_anywhere prime hp start_
  omega

#print axioms fixed_prime_plateau
#print axioms mixed_fixed_colors
#print axioms maran_conjecture_large_prime
#print axioms lower_loglog_wait
#print axioms prime_wait_diverges
end Erdos142PrimeRigidity
