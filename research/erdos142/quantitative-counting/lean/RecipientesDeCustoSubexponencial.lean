import RecipientesEmTodosIntervalos

/-! For a prescribed entropy exponent t, the container sizes can be kept
subexponential in t by retaining the square-root loss of the digit product.
This is a dyadic form of Pollard's modular coarse-container estimate. -/
namespace Erdos142AllLengthContainers
open Finset Real Erdos142Seven Erdos142ScaleLoss Erdos142CountingTransfer Erdos142ContainerFamilies
  Erdos142DyadicGrid Erdos142RepeatedGrids Erdos142TwoRounds Erdos142ModularSampling
set_option maxHeartbeats 2000000

theorem square_envelope {k n t u : ℕ} (hk : 3≤k) (hn : 0<n) (big : 128*k≤t)
    (square : 128*k*t≤u^2) :
    Budget k n (bill k n t) (32*(2:ℝ)^(8*u)*(r k n:ℝ)) := by
  let j := Nat.log 2 n
  have tp : 0<t := by omega
  have id : 4*(k*(32*t))=128*k*t := by ring
  by_cases room : 128*k*t≤j
  · have old := coarse_envelope hk hn (2*t) (by omega)
    have bounded (B : Finset ℕ) (inside : B⊆Icc 1 n) (cheap : Cheap k (rate (32*t)) B) :
        (B.card:ℝ)≤32*(2:ℝ)^(8*u)*(r k n:ℝ) := by
      have h := modular_size hk hn (by positivity) (id ▸ room) inside cheap
      have d := digit_loss hk hn (by positivity) (id ▸ room) (id ▸ square)
      linarith only [h,d]
    exact enlarge (refine_rate (by omega : 1<k) old (allowed_rate hk big) bounded)
      (combine_bill tp) le_rfl
  · have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    have le : j+1≤u^2 := by omega
    have ln := log_le_log (by exact_mod_cast hn : 0<(n:ℝ))
      (by exact_mod_cast upper.le : (n:ℝ)≤((2^(j+1):ℕ):ℝ))
    have bound := behrend_power hk hn (ln.trans (log_dyadic le))
    have zp := mul_nonneg (by positivity : 0≤(2:ℝ)^(8*u)) (Nat.cast_nonneg (α:=ℝ) (r k n))
    exact enlarge (initial k n) (by dsimp [bill,coefficient,rate]; positivity) (by nlinarith only [bound,zp])

#print axioms square_envelope
end Erdos142AllLengthContainers
