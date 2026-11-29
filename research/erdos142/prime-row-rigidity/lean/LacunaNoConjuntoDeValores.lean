import SomasDeterminamAsRaizes
import GrauDosPolinomiosDePermutacao

/-! The prime-field case of the value-set gap of Wan, Shiue and Chen.
After one representative of each image value is removed, Newton identities
compare the remaining repeated values to all missing values. -/
namespace Erdos142ValueSets
open Finset Polynomial
set_option maxHeartbeats 2600000
variable {ell : ℕ} [Fact ell.Prime]
local notation "K" => ZMod ell

theorem sum_below_top (P : K[X]) (small : P.natDegree < ell-1) : ∑ x : K,P.eval x=0 := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [sum_comm]
  apply sum_eq_zero;intro i hi
  have deg_ := mem_range_succ_iff.mp hi
  rw [←mul_sum,FiniteField.sum_pow_lt_card_sub_one K i (by rw [ZMod.card];omega),mul_zero]

theorem permutation_of_few_missing (P : K[X]) {m E : ℕ} (degree_ : P.natDegree ≤ m)
    (m1 : 1 ≤ m) (few : ell-(univ.image P.eval).card ≤ E) (room : m*E < ell-1) :
    Function.Bijective P.eval := by
  classical
  let f:=P.eval
  let Y:=univ.image f
  let rep (y : K) := if h : y∈Y then (mem_image.mp h).choose else 0
  have repVal (y : K) (hy : y∈Y) : f (rep y)=y := by
    simpa only [rep,dif_pos hy] using (mem_image.mp hy).choose_spec.2
  have inject : Set.InjOn rep (Y:Set K) := by
    intro y hy z hz e
    rw [←repVal y hy,←repVal z hz,e]
  let B:=Y.image rep
  let D:=ell-Y.card
  let extra:=univ \ B
  let missing:=univ \ Y
  have bc : B.card=Y.card := card_image_of_injOn inject
  have ec : extra.card=D := by simp [extra,D,card_sdiff,bc,ZMod.card]
  have mc : missing.card=D := by simp [missing,D,card_sdiff,ZMod.card]
  have dE : D ≤ E := few
  have one := Nat.le_mul_of_pos_left E m1
  have ds : D < ell := by omega
  have moments (t : ℕ) (tp : 1 ≤ t) (td : t ≤ D) : (∑ i:extra,(f i)^t)=∑ y:missing,(y:K)^t := by
    have same : (∑ i∈B,(f i)^t)=∑ y∈Y,y^t := by
      dsimp only [B];rw [sum_image inject];apply sum_congr rfl
      intro y hy;rw [repVal y hy]
    have cap := Nat.mul_le_mul degree_ (td.trans dE)
    have poly := sum_below_top (P^t) (by rw [natDegree_pow,Nat.mul_comm];omega)
    simp only [eval_pow] at poly
    have ordinary := FiniteField.sum_pow_lt_card_sub_one K t (by rw [ZMod.card];omega)
    have u := sum_sdiff (f:=fun i => (f i)^t) B.subset_univ
    have v := sum_sdiff (f:=fun y : K => y^t) Y.subset_univ
    change (∑ i∈extra,(f i)^t)+(∑ i∈B,(f i)^t)=∑ i:K,(P.eval i)^t at u
    change (∑ y∈missing,y^t)+(∑ y∈Y,y^t)=∑ y:K,y^t at v
    rw [same,poly] at u;rw [ordinary] at v
    calc
      _ = ∑ i∈extra,(f i)^t := extra.sum_coe_sort (fun i => (f i)^t)
      _ = ∑ y∈missing,y^t := add_right_cancel (u.trans v.symm)
      _ = _ := (missing.sum_coe_sort (fun y => y^t)).symm
  have roots := same_roots_of_power_sums (fun i:extra => f i) (fun y:missing => (y:K))
    (D:=D) (by simp [ec]) (by simp [mc]) ds moments
  have empty : D=0 := by
    by_contra n
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < extra.card)
    obtain ⟨y,e⟩ := roots ⟨i,hi⟩
    have present : f i∈Y := mem_image_of_mem _ (mem_univ _)
    exact (mem_sdiff.mp y.property).2 (e ▸ present)
  apply Function.Surjective.bijective_of_finite
  intro y
  have yn : y∈Y := by
    by_contra absent
    have inside : y∈missing := mem_sdiff.mpr ⟨mem_univ _,absent⟩
    have positive := card_pos.mpr ⟨y,inside⟩;omega
  exact ⟨rep y,repVal y yn⟩

#print axioms permutation_of_few_missing
end Erdos142ValueSets
