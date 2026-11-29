import ProdutosDeDigitosCurtos
import FamiliasDeRecipientes

/-! Iterating ordinary prime grids with doubled exponents. At each stage the
parent grows by at most 2^(8t) times the extremal size while its next
fingerprint density is 2^(-16t). No modular grid is used. -/
namespace Erdos142RepeatedGrids
open Finset Real Erdos142Seven Erdos142DyadicGrid Erdos142TwoRounds
  Erdos142ContainerFamilies Erdos142CountingTransfer
set_option maxHeartbeats 2200000

noncomputable def stepBill (k n u : ℕ) : ℝ :=
  (128*(k:ℝ)^2*rate (8*u)*(r k n:ℝ)+1)*log ((n:ℝ)+1)

theorem step_bill_nonneg (k n u : ℕ) : 0 ≤ stepBill k n u := by
  have ln : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  dsimp [stepBill,rate]
  positivity

theorem charge {k n u t : ℕ} (ut : u≤t) :
    (8*(k:ℝ)^2*rate (16*t)*(16*(2:ℝ)^(8*t)*(r k n:ℝ))+1)*log ((n:ℝ)+1)
      ≤ stepBill k n u := by
  have half : rate (16*t)*(2:ℝ)^(8*t)=rate (8*t) := by
    rw [show 16*t=2*(8*t) by ring,rate_double]
  have monotone := rate_antitone (Nat.mul_le_mul_left 8 ut)
  have ln : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  apply mul_le_mul_of_nonneg_right _ ln
  change _ ≤ 128*(k:ℝ)^2*rate (8*u)*(r k n:ℝ)+1
  have id : 8*(k:ℝ)^2*rate (16*t)*(16*(2:ℝ)^(8*t)*(r k n:ℝ))=
    (128*(k:ℝ)^2*(r k n:ℝ))*(rate (16*t)*(2:ℝ)^(8*t)) := by ring
  rw [id,half]
  nlinarith only [mul_le_mul_of_nonneg_left monotone (by positivity : 0 ≤ 128*(k:ℝ)^2*(r k n:ℝ))]

/-- For a terminal exponent u and any larger admissible exponent t, an
arbitrary size estimate for a cheap child at t can be realized by a cheap
family in entropy. The ambient exponent j is used only as a crude bound
on the number of rounds. -/
theorem iterate {k n u : ℕ} (hk : 3≤k) (hn : 0<n) (large : 128*k≤u)
    (low : rate (16*u)≤1/(8*(k:ℝ)^2))
    (err : (Nat.log 2 n:ℝ)*rate (16*u) ≤ 1/2)
    (t : ℕ) (ut : u≤t) (room : 64*k*t≤Nat.log 2 n) {U : ℝ}
    (upper : ∀ B ⊆ Icc 1 n, Cheap k (rate (16*t)) B → (B.card:ℝ) ≤ U) :
    Budget k n (((Nat.log 2 n-t+1:ℕ):ℝ)*stepBill k n u) U := by
  let j := Nat.log 2 n
  let R : ℝ := r k n
  let b := stepBill k n u
  let A := 16*(2:ℝ)^(8*t)*R
  have pos : 0<t := by omega
  have bp : 0≤b := step_bill_nonneg .. 
  have tl : rate (16*t)≤1/(8*(k:ℝ)^2) := (rate_antitone (Nat.mul_le_mul_left _ ut)).trans low
  have qp : 0<rate (16*t) := by dsimp [rate]; positivity
  by_cases next : 128*k*t ≤ j
  · have rm : 64*k*(2*t) ≤ Nat.log 2 n := by simpa [j,show 64*k*(2*t)=128*k*t by ring] using next
    have err' := (mul_le_mul_of_nonneg_left (rate_antitone (show 16*u ≤ 32*t by omega))
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))).trans err
    have par := iterate hk hn large low err (2*t) (by omega) rm (U:=A)
      (fun _ inside cheap => square_parent hk hn (large.trans ut) next err' inside
        (by simpa only [show 16*(2*t)=32*t by ring] using cheap))
    have new := refine_cover (by omega : 1<k) par qp tl upper
    apply enlarge new _ le_rfl
    apply (add_le_add le_rfl (charge (k:=k) (n:=n) ut)).trans
    have two : 2*t≤j := by
      have h := Nat.mul_le_mul_right t (show 2≤128*k by omega)
      omega
    have le : (j-2*t+1)+1 ≤ j-t+1 := by omega
    have cast : ((j-2*t+1:ℕ):ℝ)+1 ≤ (j-t+1:ℕ) := by exact_mod_cast le
    change ((j-2*t+1:ℕ):ℝ)*b+b ≤ ((j-t+1:ℕ):ℝ)*b
    linarith only [mul_le_mul_of_nonneg_right cast bp]
  · have cap := initial_parent hk hn (large.trans ut) (by omega : Nat.log 2 n<128*k*t)
    have ar : (n:ℝ)≤A := cap.trans (by
      dsimp [A,R]
      nlinarith only [mul_nonneg (by positivity : 0≤(2:ℝ)^(8*t)) (Nat.cast_nonneg (α:=ℝ) (r k n))])
    have par := enlarge (initial k n) le_rfl ar
    have new := refine_cover (by omega : 1<k) par qp tl upper
    apply enlarge new _ le_rfl
    rw [zero_add]
    apply (charge (k:=k) (n:=n) ut).trans
    change b ≤ ((j-t+1:ℕ):ℝ)*b
    have one : (1:ℝ) ≤ (j-t+1:ℕ) := by exact_mod_cast (show 1≤j-t+1 by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one bp
termination_by Nat.log 2 n-t
decreasing_by
  have h := Nat.mul_le_mul_right t (show 2≤128*k by omega)
  change Nat.log 2 n-2*t<Nat.log 2 n-t
  omega

#print axioms iterate
end Erdos142RepeatedGrids
