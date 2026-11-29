import GrauLogaritmicoDoTraco

/-! Large-step differences on finite intervals. The argument uses commuting
finite differences and telescoping, without extending a run to infinite rows.
When a_m is the last nonzero Newton coefficient, |a_m| h^m ≤ 2^m p. -/
namespace Erdos142Newton
open Finset Function
open scoped fwdDiff
set_option maxHeartbeats 2400000

theorem commute_differences (h : ℕ) :
    Function.Commute (fwdDiff 1 : (ℕ → ℤ) → (ℕ → ℤ)) (fwdDiff h) := by
  intro f;funext x;dsimp [fwdDiff]
  rw [show x+1+h=x+h+1 by omega];abel

theorem dilate_constant_top (f : ℕ → ℤ) (m h L : ℕ) (c : ℤ) (hp : 0 < h)
    (top_ : ∀ x,x+m<L → ((fwdDiff 1)^[m] f) x=c)
    {x : ℕ} (room : x+m*h<L) : ((fwdDiff h)^[m] f) x=(h:ℤ)^m*c := by
  induction m generalizing f L c x with
  | zero => simpa using top_ x (by simpa using room)
  | succ m ih =>
    let F := (fwdDiff 1)^[m] f
    have last_ : x+m*h+h<L := by rwa [Nat.succ_mul,Nat.add_assoc] at *
    have telescopes (y k : ℕ) (fit : y+k+m<L) : F (y+k)-F y=(k:ℤ)*c := by
      induction k with
      | zero => simp
      | succ k prev =>
        have past := prev (by omega)
        have step := top_ (y+k) (by omega)
        rw [Function.iterate_succ_apply'] at step
        change F (y+k+1)-F (y+k)=c at step
        rw [Nat.cast_succ,add_mul,one_mul]
        change F (y+k+1)-F y=_
        omega
    have smaller (y : ℕ) (fit : y+m<L-h) :
        ((fwdDiff 1)^[m] (fwdDiff h f)) y=(h:ℤ)*c := by
      rw [((commute_differences h).iterate_left m) f]
      exact telescopes y h (by omega)
    have res := ih (fwdDiff h f) (L-h) ((h:ℤ)*c) smaller (x:=x) (by omega)
    rw [Function.iterate_succ_apply,res,pow_succ];ring

theorem constant_top {f : ℕ → ℤ} {L m : ℕ}
    (higher : ∀ k,m<k → k<L → coeff f k=0) (x : ℕ) (fit : x+m<L) :
    ((fwdDiff 1)^[m] f) x=coeff f m := by
  let g := (fwdDiff 1)^[m] f
  change g x=coeff f m
  rw [←interpolation g x]
  have comp (i : ℕ) : coeff g i=coeff f (i+m) := by simp only [coeff,g,Function.iterate_add_apply]
  unfold partialSum
  rw [sum_eq_single 0]
  · simp [comp]
  · intro k hk ne
    have small := mem_range_succ_iff.mp hk
    rw [comp,higher _ (by omega) (by omega),mul_zero]
  · simp

theorem large_step_bound {f : ℕ → ℤ} {p m L h : ℕ} (hp : 0<h) (room : m*h<L)
    (higher : ∀ k,m<k → k<L → coeff f k=0)
    (bounded : ∀ x,x<L → |f x|≤(p:ℤ)) :
    h^m*(coeff f m).natAbs ≤ 2^m*p := by
  let g (i : ℕ) := f (i*h)
  have res := dilate_constant_top f m h L (coeff f m) hp (constant_top higher) (x:=0) (by simpa using room)
  have same : coeff g m=((fwdDiff h)^[m] f) 0 := by
    simp only [coeff,fwdDiff_iter_eq_sum_shift,g,nsmul_eq_mul,mul_one,Nat.zero_add]
  have bound := coefficient_size (f:=g) (k:=m) (fun i hi => bounded _ ((Nat.mul_le_mul_right h hi).trans_lt room))
  rw [same,res,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at bound
  exact bound

#print axioms large_step_bound
end Erdos142Newton
