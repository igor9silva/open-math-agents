import ColunaForcadaNaJanela
import Mathlib.NumberTheory.Primorial

/-! The shifted progression in 555tery's diagonal-window argument.
Original argument: https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318
For every step coprime to the anchor spacing, the required hitting
point is a nonanchor. Multiplication gives a primorial obstruction. -/
namespace Erdos142Diagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2400000

def anchors (x b B : ℕ) := (Icc 1 B).image (fun i => x+i*b)
def freeSites (x b q B : ℕ) (H : Finset ℕ) :=
  (H ∩ Icc (x-q*B) (x+B*b)) \ anchors x b B

theorem coprime_step {p N x q b B d : ℕ} {H : Finset ℕ} (length_ : q+b=p)
    (bpos : 0 < b) (dpos : 0 < d) (dB : d ≤ B) (cop : b.Coprime d)
    (left_ : q*B < x) (right_ : x+B*b ≤ N) (kept : x∉H) (hit : hits p N H) :
    ∃ y∈freeSites x b q B H, 0 < gap x y ∧ d∣gap x y := by
  let u := x-q*d
  have qd := Nat.mul_le_mul_left q dB
  have end_ : u+(p-1)*d=x+(b-1)*d := by
    have eq := congrArg (·*d) (show p-1=q+(b-1) by omega)
    simp only [Nat.add_mul] at eq
    dsimp only [u];omega
  have bd : (b-1)*d ≤ B*b := (Nat.mul_le_mul (Nat.sub_le b 1) dB).trans_eq (mul_comm b B)
  have valid_ : valid p N (u,d) := ⟨by dsimp only [u];omega,dpos,by change u+(p-1)*d ≤ N;omega⟩
  obtain ⟨i,ip,hy⟩ := hit _ valid_
  let y := u+i*d
  change y∈H at hy
  have iEnd := Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
  have loc : y∈Icc (x-q*B) (x+B*b) := mem_Icc.mpr ⟨by dsimp only [u,y];omega,by dsimp only [y];omega⟩
  have miss : y≠x := fun eq => kept (eq ▸ hy)
  have post (qi : q ≤ i) : y=x+(i-q)*d := by
    have c := congrArg (·*d) (show q+(i-q)=i by omega)
    simp only [Nat.add_mul] at c
    dsimp only [y,u];omega
  have pre (iq : i ≤ q) : x=y+(q-i)*d := by
    have c := congrArg (·*d) (show i+(q-i)=q by omega)
    simp only [Nat.add_mul] at c
    dsimp only [y,u];omega
  have outside : y∉anchors x b B := by
    intro inside
    obtain ⟨k,hk,at_⟩ := mem_image.mp inside
    have kpos := (mem_Icc.mp hk).1
    have kb := Nat.mul_pos kpos bpos
    have qi : q ≤ i := by by_contra! less;have same := pre less.le;omega
    have eq : k*b=(i-q)*d := by rw [post qi] at at_;omega
    have div := cop.dvd_of_dvd_mul_right (show b∣(i-q)*d by rw [←eq];exact dvd_mul_left ..)
    have nz : 0 < i-q := by by_contra! z;rw [show i-q=0 by omega,Nat.zero_mul] at eq;omega
    have size := Nat.le_of_dvd nz div
    omega
  refine ⟨y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy,loc⟩,outside⟩,by unfold gap;split <;> omega,?_⟩
  by_cases qi : q ≤ i
  · have eq := post qi
    rw [show gap x y=(i-q)*d by unfold gap;split <;> omega]
    exact dvd_mul_left .. 
  · have eq := pre (by omega)
    rw [show gap x y=(q-i)*d by unfold gap;split <;> omega]
    exact dvd_mul_left ..

theorem primorial_dvd {p N x q b B : ℕ} {H : Finset ℕ} (length_ : q+b=p) (bpos : 0 < b)
    (left_ : q*B < x) (right_ : x+B*b ≤ N) (kept : x∉H) (hit : hits p N H) :
    primorial B ∣ b*∏ y∈freeSites x b q B H,gap x y := by
  let z := b*∏ y∈freeSites x b q B H,gap x y
  have each {r : ℕ} (hr : r∈Nat.primesLE B) : r∣z := by
    have h := Nat.prime_of_mem_primesLE hr
    by_cases rb : r∣b
    · exact dvd_mul_of_dvd_left rb _
    · have cop := (h.coprime_iff_not_dvd.mpr rb).symm
      obtain ⟨y,where_,_,div⟩ := coprime_step length_ bpos h.pos (Nat.mem_primesLE.mp hr).1 cop left_ right_ kept hit
      exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (gap x) where_)) _
  have ss : Nat.primesLE B ⊆ z.primeFactors := by
    intro r hr
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_of_mem_primesLE hr,each hr,?_⟩
    have pos := Finset.prod_pos (f:=gap x) (s:=freeSites x b q B H) (fun y hy => by
      have mem := (mem_inter.mp (mem_sdiff.mp hy).1).1
      have ne : x≠y := fun eq => kept (eq ▸ mem)
      unfold gap;split <;> omega)
    exact (Nat.mul_pos bpos pos).ne'
  rw [primorial_eq_prod_primesLE]
  exact (Finset.prod_dvd_prod_of_subset _ _ id ss).trans (Nat.prod_primeFactors_dvd z)

theorem rows_touched {p l B : ℕ} (pp : 0 < p) (pos : 0 < l) :
    row p (l+B*p)=row p l+B := by
  unfold row
  rw [show l+B*p-1=(l-1)+B*p by omega,Nat.add_mul_div_right _ _ pp]

#print axioms coprime_step
#print axioms primorial_dvd
#print axioms rows_touched
end Erdos142Diagonal
