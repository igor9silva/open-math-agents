import ParidadeDosLocaisOmitidos

/-! In a sufficiently long hitting set with a small average deficit,
consecutive windows of omitted sites determine the whole residue pattern
for each affordable modulus. The modulus may exceed the covering bound
for divisors of the forbidden spacings. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites
set_option maxHeartbeats 1700000

theorem full_hole_window {p m d c n t a slack : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (d2 : 2 ≤ d) (cover : CoveredAbove p (p+m) d) (price : m*(2*d+t+1)+slack ≤ p+m)
    (long : c*p ≤ n+slack) (tp : 0 < t) (a1 : 0 < a) (ac : a+t ≤ c) :
    (range t).image (fun j => y (a+j)%t)=range t := by
  let k:=p+m
  let D:=deficit k y
  let b:=a-1
  have ba : b+1=a := by dsimp only [b];omega
  have bc : b+t+1 ≤ c := by omega
  have budget : m*(2*d+t+1) ≤ p+m := by omega
  have fee:=(Nat.mul_le_mul_left m (show 2*d+1 ≤ 2*d+t+1 by omega)).trans budget
  have left_:=interval_cost ord kp hit cover d2 fee 0 b (Nat.zero_le _) (by omega)
  have right_:=interval_cost ord kp hit cover d2 fee (b+t+1) c bc le_rfl
  change D 0+m*(b-0) ≤ D b+m*d at left_
  rw [show D 0=0 by simp [D,deficit],Nat.zero_add,Nat.sub_zero] at left_
  change D (b+t+1)+m*(c-(b+t+1)) ≤ D c+m*d at right_
  have last_:=deficit_eq ord kp hit (i:=c) le_rfl
  rw [ord.last_,Nat.add_mul,Nat.mul_comm p c] at last_
  change D c+(n+1)=c*p+m*c at last_
  have dec:=congrArg (m*·) (show c=b+(t+1)+(c-(b+t+1)) by omega)
  simp only [Nat.mul_add,Nat.mul_one] at dec
  have bound : m*d+m*d+m*t+m+slack ≤ k := by convert price using 1;ring
  have first:=deficit_eq ord kp hit (i:=b) (by omega)
  have final_:=deficit_eq ord kp hit (i:=b+t+1) bc
  change D b+y b=k*b at first
  change D (b+t+1)+y (b+t+1)=k*(b+t+1) at final_
  rw [Nat.mul_succ,Nat.mul_add] at final_
  have space : y b+k*t < y (b+t+1) := by omega
  have inj:=window_injective ord kp hit tp bc space
  rw [ba] at inj
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨u,_,rfl⟩:=mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ tp)
  · rw [card_image_of_injOn inj]

theorem periodic_holes {p m d c n t i slack : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (d2 : 2 ≤ d) (cover : CoveredAbove p (p+m) d) (price : m*(2*d+t+1)+slack ≤ p+m)
    (long : c*p ≤ n+slack) (tp : 0 < t) (i1 : 0 < i) (ic : i+t < c) :
    y i ≡ y (i+t) [MOD t] := by
  have left_:=full_hole_window ord kp hit d2 cover price long tp i1 (by omega : i+t ≤ c)
  have right_:=full_hole_window ord kp hit d2 cover price long tp (by omega : 0 < i+1) (by omega)
  have inj : Set.InjOn (fun j => y (i+j)%t) (range t:Set ℕ) := card_image_iff.mp (by rw [left_])
  have mem : y i%t∈(range t).image (fun j => y (i+1+j)%t) := by
    rw [right_];exact mem_range.mpr (Nat.mod_lt _ tp)
  obtain ⟨j,hj,eq⟩:=mem_image.mp mem
  have jt:=mem_range.mp hj
  have last_ : j+1=t := by
    by_contra ne
    have collide : y (i+(j+1))%t=y (i+0)%t := by
      simpa only [show i+(j+1)=i+1+j by omega,Nat.add_zero] using eq
    have wrong:=inj (mem_range.mpr (by omega : j+1 < t)) (mem_range.mpr tp) collide
    omega
  change y i%t=y (i+t)%t
  simpa only [show i+1+j=i+t by omega] using eq.symm

theorem no_long_spacing {p m d c n slack : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (d2 : 2 ≤ d) (dc : d < c) (cover : CoveredAbove p (p+m) d)
    (price : m*(3*d+1)+slack ≤ p+m) (long : c*p ≤ n+slack) :
    ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+p := by
  intro j j1 jc
  by_contra! big
  let v:=y (j+1)-y j
  have unit:=unit_gap ord kp hit (j:=j) (by omega)
  have eq : y (j+1)=y j+v := by dsimp only [v];omega
  obtain ⟨t,t2,td,div⟩:=cover v (by omega) (by omega)
  have same : y j%t=y (j+1)%t := by
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod]
  let a:=max 1 (j+2-t)
  have a1 : 0 < a := by dsimp only [a];omega
  have aj : a ≤ j := by dsimp only [a];omega
  have jt : j+1 < a+t := by dsimp only [a];omega
  have ac : a+t ≤ c := by dsimp only [a];omega
  have bill:=Nat.mul_le_mul_left m (show 2*d+t+1 ≤ 3*d+1 by omega)
  have full:=full_hole_window ord kp hit d2 cover (by omega : m*(2*d+t+1)+slack ≤ p+m) long
    (by omega : 0 < t) a1 ac
  have inj : Set.InjOn (fun i => y (a+i)%t) (range t:Set ℕ) := card_image_iff.mp (by rw [full])
  have clash:=inj (x₁:=j-a) (x₂:=j+1-a) (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by
    change y (a+(j-a))%t=y (a+(j+1-a))%t
    rwa [show a+(j-a)=j by omega,show a+(j+1-a)=j+1 by omega])
  omega

#print axioms full_hole_window
#print axioms periodic_holes
end Erdos142OrderedSites
