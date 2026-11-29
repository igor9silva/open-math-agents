import DuasAusenciasForcadas
import IntervaloComQLacunas

namespace Erdos142DivisorLoss
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness Erdos142ScaleLoss
open Erdos142DoubleOmission Erdos142PeriodicHoles
set_option maxHeartbeats 1800000

def oddSide (k : ℕ) := if k%2=0 then k-1 else k
noncomputable def missing (A : Set ℕ) (k q : ℕ) : Finset ℕ := Icc 1 (q*k) \ prefixSet A (q*k)
def residue (q x : ℕ) := (x-1)%q

private theorem miss_iff {A : Set ℕ} {k q x : ℕ} :
    x∈missing A k q ↔ x∈Icc 1 (q*k) ∧ x∉A := by
  rw [missing,mem_sdiff]
  constructor
  · rintro ⟨loc,h⟩
    exact ⟨loc,fun ax => h (in_prefix.mpr ⟨mem_Icc.mp loc,ax⟩)⟩
  · rintro ⟨loc,h⟩
    exact ⟨loc,fun ax => h (in_prefix.mp ax).2⟩

private theorem census (A : Set ℕ) (k q : ℕ) :
    (missing A k q).card+count A (q*k)=q*k := by
  have sub : prefixSet A (q*k)⊆Icc 1 (q*k) := fun _ mem => mem_Icc.mpr (in_prefix.mp mem).1
  simpa [missing,count] using card_sdiff_add_card_eq_card sub

theorem every_residue {k q : ℕ} (hk : 1<k) (hq : 0<q) {A : Set ℕ} (free : A.IsAPOfLengthFree k) :
    range q ⊆ (missing A k q).image (residue q) := by
  intro b hb
  have small := mem_range.mp hb
  have absent := (free_iff hk A).mp free (b+1) q hq
  push Not at absent
  obtain ⟨i,ik,out⟩ := absent
  refine mem_image.mpr ⟨b+1+i*q,miss_iff.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,out⟩,?_⟩
  · have le := Nat.mul_le_mul_right q (Nat.succ_le_of_lt ik)
    rw [Nat.succ_mul,Nat.mul_comm k q] at le
    omega
  · unfold residue
    rw [show b+1+i*q-1=b+i*q by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

theorem ray_upper {k q : ℕ} (hk : 1<k) (hq : 0<q) : r k (q*k)≤q*k-q := by
  obtain ⟨S,fit,free,sz⟩ := ProgressionProduct.extremizer hk (q*k)
  have eq : prefixSet (S:Set ℕ) (q*k)=S := by
    ext x
    exact ⟨fun h => (in_prefix.mp h).2,fun h => in_prefix.mpr ⟨mem_Icc.mp (fit h),h⟩⟩
  have cost := (card_le_card (every_residue hk hq free)).trans card_image_le
  rw [card_range] at cost
  have total := census (S:Set ℕ) k q
  change S.card = r k (q*k) at sz
  simp only [count,eq,sz] at total
  omega

theorem ray_exact {q k : ℕ} (hq : 1≤q) (large : (q+1)*q.factorial≤k) :
    r k (q*k)=q*k-q := by
  have qk : q<k := lt_of_lt_of_le (by nlinarith [Nat.factorial_pos q] : q<(q+1)*q.factorial) large
  exact le_antisymm (ray_upper (by omega) hq) (ray_lower hq large)

theorem shortfall_of_collision {q k : ℕ} (hq : 3≤q) (hk : 3≤k) (div : q∣oddSide k)
    (competitor : q*k-q≤r k (q*k)) {A : Set ℕ} (free : A.IsAPOfLengthFree k) :
    ∃ n≤q*k,count A n<r k n := by
  by_contra! perfect
  have eq (n : ℕ) (h : n≤q*k) : r k n=count A n :=
    le_antisymm (perfect n h) (free_count_le free n)
  have horizon := Nat.mul_le_mul_right k hq
  obtain ⟨out1,out2⟩ := first_two hk free (fun n hn => eq n (hn.trans horizon))
  let y := beforeSecond k+1
  have ey : y=k+oddSide k := by dsimp [y,beforeSecond,oddSide]; split_ifs <;> omega
  have od : 0<oddSide k ∧ oddSide k≤k := by unfold oddSide; split_ifs <;> omega
  have b1 : k∈missing A k q := miss_iff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,out1⟩
  have b2 : y∈missing A k q := miss_iff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,out2⟩
  have collision : residue q y=residue q k := by
    unfold residue
    rw [show y-1=k-1+oddSide k by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod]
  have cover' := card_le_card (every_residue (k:=k) (q:=q) (by omega) (by omega) free)
  rw [card_range] at cover'
  have total := census A k q
  rw [eq _ le_rfl] at competitor
  have bound : (missing A k q).card≤q := by omega
  have inj := card_image_iff.mp (le_antisymm card_image_le (bound.trans cover'))
  have coincide : y=k := inj b2 b1 collision
  omega

theorem factor_of_collision {q k : ℕ} (hq : 3≤q) (hk : 3≤k) (div : q∣oddSide k)
    (competitor : q*k-q≤r k (q*k)) : 1+1/((q:ℝ)*k) ≤ bestFactor k := by
  obtain ⟨A,_,free,bound⟩ := (best_is_attained hk).1
  obtain ⟨n,hn,miss⟩ := shortfall_of_collision hq hk div competitor free
  have gap : (count A n:ℝ)+1≤r k n := by exact_mod_cast (show count A n+1≤r k n by omega)
  have room : (count A n:ℝ)≤(q:ℝ)*k := by exact_mod_cast (free_count_le free n).trans ((interval_cap k n).trans hn)
  have nz := sub_nonneg.mpr (best_range hk).1
  have needed : (1:ℝ)≤(bestFactor k-1)*count A n := by nlinarith only [gap,bound n]
  have ratio := (div_le_iff₀ (by positivity : (0:ℝ)<(q:ℝ)*k)).mpr (needed.trans (mul_le_mul_of_nonneg_left room nz))
  linarith only [ratio]

theorem divisor_loss {q k : ℕ} (hq : 3≤q) (large : (q+1)*q.factorial≤k) (div : q∣oddSide k) :
    1+1/((q:ℝ)*k) ≤ bestFactor k := by
  have qk : q<k := lt_of_lt_of_le (by nlinarith [Nat.factorial_pos q] : q<(q+1)*q.factorial) large
  exact factor_of_collision hq (by omega) div (ray_lower (by omega) large)

#print axioms ray_exact
#print axioms divisor_loss
end Erdos142DivisorLoss
