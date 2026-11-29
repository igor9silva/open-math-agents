import JanelaDiagonalDe555tery
import DuasEscalasDeLinhas
import Mathlib.NumberTheory.Chebyshev

/-! Effective, unconditional form of the diagonal window cost in log 7
of 555tery's research. Both orientations follow by reflecting the interval;
this module states the forward orientation. The window meets B+1 rows. -/
namespace Erdos142Diagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def rowSurplus (p v K : ℕ) (H : Finset ℕ) :=
  ∑ i∈range K,((rowHoles p (v+i) H).card-1)

theorem window_by_surplus (p v K : ℕ) (H : Finset ℕ) :
    (window p v K H).card ≤ K+rowSurplus p v K H := by
  induction K with
  | zero => simp [window,rowSurplus]
  | succ K ih =>
    rw [window_append p v K 1]
    unfold rowSurplus at ih ⊢
    rw [sum_range_succ]
    change (window p v K H).card+(rowHoles p (v+K) H).card ≤ _
    omega

theorem diagonal_surplus {p x q b B : ℕ} {H : Finset ℕ} (length_ : q+b=p) (bpos : 0 < b)
    (left_ : q*B < x) (holes : ∀ k∈Icc 1 B,x+k*b∈H) :
    (freeSites x b q B H).card ≤ 1+rowSurplus p (row p (x-q*B)) (B+1) H := by
  let l := x-q*B
  let v := row p l
  let W := H∩Icc l (x+B*b)
  have pp : 0 < p := by omega
  have l1 : 0 < l := by dsimp only [l];omega
  have width : l+B*p=x+B*b := by
    have eq := congrArg (B*·) length_
    rw [Nat.mul_add,Nat.mul_comm B q] at eq;dsimp only [l];omega
  have cover : W⊆window p v (B+1) H := by
    intro y hy
    obtain ⟨m,loc⟩ := mem_inter.mp hy
    obtain ⟨low,high⟩ := mem_Icc.mp loc
    have mono {a b : ℕ} (ab : a ≤ b) : row p a ≤ row p b := Nat.div_le_div_right (Nat.sub_le_sub_right ab 1)
    have lo := mono low
    rw [←width] at high
    have hi := mono high
    rw [rows_touched pp l1] at hi
    exact (window_iff pp (by omega)).mpr ⟨m,lo,by change row p l+B ≥ row p y at hi;dsimp only [v];omega⟩
  have in_ : anchors x b B⊆W := by
    intro y hy;obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have cap := Nat.mul_le_mul_right b (mem_Icc.mp hk).2
    exact mem_inter.mpr ⟨holes k hk,mem_Icc.mpr ⟨by dsimp only [l];omega,by omega⟩⟩
  have number : (anchors x b B).card=B := by
    unfold anchors;rw [card_image_of_injOn,Nat.card_Icc];omega
    intro i hi k hk eq
    exact Nat.eq_of_mul_eq_mul_right bpos (Nat.add_left_cancel eq)
  have split_ := card_sdiff_add_card_eq_card in_
  change (freeSites x b q B H).card+(anchors x b B).card=W.card at split_
  have used := (card_le_card cover).trans (window_by_surplus p v (B+1) H)
  rw [number] at split_;change _ ≤ 1+rowSurplus p v (B+1) H;omega

theorem theta_cost {p N x q b B : ℕ} {H : Finset ℕ} (length_ : q+b=p) (bpos : 0 < b)
    (Bpos : 0 < B) (left_ : q*B < x) (right_ : x+B*b ≤ N) (kept : x∉H) (hit : hits p N H) :
    Chebyshev.theta B ≤ Real.log b + (freeSites x b q B H).card*Real.log (B*p) := by
  let U := freeSites x b q B H
  have pp : 0 < p := by omega
  have bounds (y : ℕ) (hy : y∈U) : 0 < gap x y ∧ gap x y ≤ B*p := by
    obtain ⟨m,loc⟩ := mem_inter.mp (mem_sdiff.mp hy).1
    obtain ⟨lo,hi⟩ := mem_Icc.mp loc
    have ne : y≠x := fun eq => kept (eq ▸ m)
    have l := Nat.mul_le_mul_right B (show q ≤ p by omega)
    rw [Nat.mul_comm q B,Nat.mul_comm p B] at l
    have r := Nat.mul_le_mul_left B (show b ≤ p by omega)
    have qB : q*B=B*q := mul_comm .. 
    unfold gap;split <;> omega
  have prodPos := Finset.prod_pos (s:=U) (f:=gap x) (fun y hy => (bounds y hy).1)
  have le := Nat.le_of_dvd (Nat.mul_pos bpos prodPos) (primorial_dvd length_ bpos left_ right_ kept hit)
  have bound : (∏ y∈U,gap x y) ≤ (B*p)^U.card := by
    calc
      _ ≤ ∏ _y∈U,B*p := Finset.prod_le_prod' (fun y hy => (bounds y hy).2)
      _ = _ := by simp
  have big := le.trans (Nat.mul_le_mul_left b bound)
  have cast_ : (primorial B:ℝ) ≤ (b:ℝ)*((B:ℝ)*(p:ℝ))^U.card := by exact_mod_cast big
  have positive : (0:ℝ) < primorial B := by exact_mod_cast (primorial_pos B)
  have log_ := Real.log_le_log positive cast_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at log_
  simpa [Chebyshev.theta_eq_log_primorial,U] using log_

theorem effective_diagonal_cost {p N x q b B : ℕ} {H : Finset ℕ} (length_ : q+b=p)
    (bpos : 0 < b) (Bpos : 0 < B) (left_ : q*B < x) (right_ : x+B*b ≤ N) (kept : x∉H)
    (hit : hits p N H) (holes : ∀ k∈Icc 1 B,x+k*b∈H) :
    (B:ℝ)*Real.log 2 - Real.log (B+1) - 2*Real.sqrt B*Real.log B ≤ Real.log b+(1+(rowSurplus p (row p (x-q*B)) (B+1) H:ℝ))*Real.log (B*p) := by
  have geom := theta_cost length_ bpos Bpos left_ right_ kept hit
  have local_ := diagonal_surplus length_ bpos left_ holes
  have count : ((freeSites x b q B H).card:ℝ) ≤ 1+(rowSurplus p (row p (x-q*B)) (B+1) H:ℝ) := by exact_mod_cast local_
  have pp : 1 ≤ p := by omega
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast Bpos
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast pp
  have nn := Real.log_nonneg (one_le_mul_of_one_le_of_one_le B1 p1)
  exact (Chebyshev.theta_ge B).trans (geom.trans (add_le_add_right (mul_le_mul_of_nonneg_right count nn) _))

#print axioms effective_diagonal_cost
end Erdos142Diagonal
