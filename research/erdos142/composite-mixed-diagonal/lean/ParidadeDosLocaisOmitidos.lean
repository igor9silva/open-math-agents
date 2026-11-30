import PrimosAntesDeComprimentosCompostos

/-! Slightly below the regular extremal length, a single modular
collision is still too expensive. Apply this to parity as well as to
the forbidden spacings above the stride. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites
set_option maxHeartbeats 2200000

theorem no_local_bill {p m d c n : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (d2 : 2 ≤ d) (cover : CoveredAbove p (p+m) d) (price : m*(3*d+1) ≤ p+m)
    (long : c*p ≤ n) {a b : ℕ} (ab : a ≤ b) (bc : b ≤ c) (width : b ≤ a+d+1) :
    deficit (p+m) y b < deficit (p+m) y a+(p+m) := by
  let k:=p+m
  let D:=deficit k y
  have fee:=(Nat.mul_le_mul_left m (show 2*d+1 ≤ 3*d+1 by omega)).trans price
  have left_:=interval_cost ord kp hit cover d2 fee 0 a (Nat.zero_le _) (by omega)
  have right_:=interval_cost ord kp hit cover d2 fee b c bc le_rfl
  change D 0+m*(a-0) ≤ D a+m*d at left_
  rw [show D 0=0 by simp [D,deficit],Nat.zero_add,Nat.sub_zero] at left_
  change D b+m*(c-b) ≤ D c+m*d at right_
  have total:=deficit_eq ord kp hit (i:=c) le_rfl
  rw [ord.last_,Nat.add_mul,Nat.mul_comm p c] at total
  change D c+(n+1)=c*p+m*c at total
  have charge : m*d+m*d+m*d+m ≤ k := by convert price using 1;ring
  have wide:=Nat.mul_le_mul_left m (show b-a ≤ d+1 by omega)
  rw [Nat.mul_succ] at wide
  have split_:=congrArg (m*·) (show c=a+(b-a)+(c-b) by omega)
  rw [Nat.mul_add,Nat.mul_add] at split_
  change D b < D a+k
  omega

theorem near_rigid {p m d c n : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (d2 : 2 ≤ d) (dc : d < c) (cover : CoveredAbove p (p+m) d) (price : m*(3*d+1) ≤ p+m)
    (long : c*p ≤ n) :
    ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+p ∧ y j%2≠y (j+1)%2 := by
  intro j j1 jc
  constructor
  · by_contra! bad
    obtain ⟨a,b,_,bc,wid,ab,cost⟩:=local_charge ord kp hit cover (l:=0) (r:=c)
      (by omega) le_rfl j1 jc bad
    exact (Nat.not_le_of_gt (no_local_bill ord kp hit d2 cover price long ab.le bc wid)) cost
  · intro same
    let a:=j-1
    have ac : a+2+1 ≤ c := by dsimp only [a];omega
    have short:=short_of_repeat (b:=a) ord kp hit (by decide : 0 < 2) ac
      (by dsimp only [a];omega : a < j) (by dsimp only [a];omega) same
    have begin_:=deficit_eq ord kp hit (i:=a) (by omega)
    have end_:=deficit_eq ord kp hit ac
    rw [Nat.mul_succ,Nat.mul_add] at end_
    have dead:=no_local_bill ord kp hit d2 cover price long (by omega : a ≤ a+2+1) ac (by omega)
    omega

theorem endpoint_bounds {p m c n i : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (short : ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+p)
    (length : c*p+2 ≤ n) (i1 : 0 < i) (ic : i < c) :
    y i ≤ i*p+m ∧ i*p+3 ≤ y i+m := by
  have begin_:=unit_gap ord kp hit (j:=0) (by omega)
  rw [ord.first,Nat.zero_add] at begin_
  have first:=advance (a:=1) (b:=i) (s:=p) (by omega) (fun j j1 ji => short j (by omega) (by omega))
  have last_:=advance (a:=i) (b:=c-1) (s:=p) (by omega) (fun j ij jc => short j (by omega) (by omega))
  have terminal:=unit_gap ord kp hit (j:=c-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c by omega),ord.last_] at terminal
  have cut:=congrArg (·*p) (show c=i+(c-1-i)+1 by omega)
  have cut':=congrArg (·*p) (show i=i-1+1 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at cut cut'
  omega

theorem parity_phase {c : ℕ} {y : ℕ→ℕ}
    (flip : ∀ j,0 < j → j+1 < c → y j%2≠y (j+1)%2) {i : ℕ} (i1 : 1 ≤ i) (ic : i < c) :
    (y i+i)%2=(y 1+1)%2 := by
  induction i,i1 using Nat.le_induction with
  | base => rfl
  | succ i i1 ih =>
    have before:=ih (by omega)
    have f:=flip i i1 ic
    omega

#print axioms near_rigid
#print axioms parity_phase
end Erdos142OrderedSites
