import FatorTendeAUm

/-! A periodic hitting set and the extremal size at a fixed multiple of the progression length. -/
namespace Erdos142PeriodicHoles
open Finset Erdos142Seven
set_option maxHeartbeats 1200000

private theorem hits_zero {s a d : ℕ} (hs : 0<s) (cop : d.Coprime s) :
    ∃ i<s,s ∣ a+i*d := by
  let : NeZero s := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d cop
  let i : ZMod s := -(a:ZMod s)*↑(u⁻¹)
  have canc : i*(d:ZMod s) = -a := by
    change -(a:ZMod s)*↑(u⁻¹)*(d:ZMod s) = -a
    rw [← ZMod.coe_unitOfCoprime d cop]
    change -(a:ZMod s)*↑(u⁻¹)*↑u = -a
    simp [mul_assoc]
  refine ⟨i.val,i.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val,canc,add_neg_cancel]

def holes (s q : ℕ) := (Icc 1 q).image (fun i : ℕ => i*s)
def kept (k q s : ℕ) := Icc 1 (q*k) \ holes s q

theorem periodic_free {k q s : ℕ} (qk : q<k) (hk : 1<k) (hs : 0<s) (sk : s≤k)
    (last : q*k<(q+1)*s) (cop : ∀ d,0<d → d≤q → d.Coprime s) :
    ((kept k q s:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff hk _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_sdiff.mp (run (k-1) (by omega))).1).2
  have dsmall : d≤q := by
    by_contra! bad
    have le := Nat.mul_le_mul_left (k-1) (show q+1≤d by omega)
    have eq := congrArg (q*·) (Nat.sub_add_cancel (show 1≤k by omega))
    simp only [Nat.mul_add,Nat.mul_one] at eq le
    rw [Nat.mul_comm (k-1) q] at le
    omega
  obtain ⟨i,lt,div⟩ := hits_zero (a:=a) hs (cop d hd dsmall)
  have ik : i<k := lt.trans_le sk
  obtain ⟨m,em⟩ := div
  have positive : 1 ≤ m := by
    by_contra! h
    have z : m=0 := by omega
    simp [z] at em
    omega
  have bound : m≤q := by
    have upper := ((mem_Icc.mp (mem_sdiff.mp (run i ik)).1).2)
    by_contra! h
    have more := Nat.mul_le_mul_right s (show q+1 ≤ m by omega)
    rw [Nat.mul_comm s m] at em
    omega
  exact (mem_sdiff.mp (run i ik)).2 (mem_image.mpr ⟨m,mem_Icc.mpr ⟨positive,bound⟩,
    (Nat.mul_comm m s).trans em.symm⟩)

theorem periodic_lower {k q s : ℕ} (qk : q<k) (hk : 1<k) (hs : 0<s) (sk : s≤k)
    (last : q*k<(q+1)*s) (cop : ∀ d,0<d → d≤q → d.Coprime s) : q*k-q≤r k (q*k) := by
  have cap := ProgressionProduct.card_le_maxCard (S:=kept k q s) sdiff_subset
    (periodic_free qk hk hs sk last cop)
  change (kept k q s).card ≤ r k (q*k) at cap
  have small : (holes s q).card≤q := by simpa [holes] using (card_image_le (s:=Icc 1 q) (f:=fun i : ℕ => i*s))
  have costs := le_card_sdiff (holes s q) (Icc 1 (q*k))
  change _ ≤ (kept k q s).card at costs
  have size : (Icc 1 (q*k) : Finset ℕ).card=q*k := by simp
  omega

theorem factorial_period {q k : ℕ} (hq : 1≤q) (large : (q+1)*q.factorial≤k) :
    ∃ s : ℕ,0<s ∧ s≤k ∧ q*k<(q+1)*s ∧ ∀ d,0<d → d≤q → d.Coprime s := by
  let F := q.factorial
  have pos : 0<F := Nat.factorial_pos q
  let t := (k-1)/F
  let s := 1+F*t
  have residual : (k-1)%F + F*t=k-1 := Nat.mod_add_div _ _
  have small := Nat.mod_lt (k-1) pos
  have nonzero : 0<k := (Nat.mul_pos (by omega) pos).trans_le large
  have sk : s≤k := by dsimp [s]; omega
  have near : k+1 ≤ s+F := by dsimp [s]; omega
  refine ⟨s,by dsimp [s]; omega,sk,?_,?_⟩
  · have expense := Nat.mul_le_mul_left (q+1) near
    change (q+1)*F≤k at large
    simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at expense large ⊢
    omega
  · intro d hd dq
    obtain ⟨z,eq⟩ := Nat.dvd_factorial hd dq
    have eqF : F=d*z := eq
    have e : s=1+d*(z*t) := by dsimp [s]; rw [eqF,Nat.mul_assoc]
    rw [e,Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right d

theorem ray_lower {q k : ℕ} (hq : 1≤q) (large : (q+1)*q.factorial≤k) : q*k-q≤r k (q*k) := by
  obtain ⟨s,hs,sk,last,cop⟩ := factorial_period hq large
  have qk : q<k := lt_of_lt_of_le (by nlinarith [Nat.factorial_pos q] : q<(q+1)*q.factorial) large
  exact periodic_lower qk (by omega) hs sk last cop

#print axioms periodic_lower
#print axioms ray_lower
end Erdos142PeriodicHoles
