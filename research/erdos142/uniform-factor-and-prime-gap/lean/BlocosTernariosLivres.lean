import Erdos142Product
import EscalasBehrend

/-! Ternary block assembly for progression-free sets. Include the singleton
1 and place a translated subset of [1,3^j] inside (2·3^j,3^(j+1)].
Every three-term progression in these intervals has a single block index. -/
namespace Erdos142TernaryAssembly
open Finset Erdos142Seven ProgressionProduct
set_option maxHeartbeats 1900000

def piece (F : ℕ→Finset ℕ) : ℕ→Finset ℕ
  | 0 => {1}
  | j+1 => (F j).image (fun x => 2*3^j+x)

def glued (F : ℕ→Finset ℕ) : Set ℕ := {x | ∃ j,x∈piece F j}
def Fits (F : ℕ→Finset ℕ) := ∀ j,F j⊆Icc 1 (3^j)

theorem top {F : ℕ→Finset ℕ} (fit : Fits F) {x i : ℕ} (hx : x∈piece F i) : 0<x ∧ x≤3^i := by
  cases i with
  | zero => have eq : x=1 := by simpa [piece] using hx
            simp [eq]
  | succ j =>
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have h := mem_Icc.mp (fit j hz)
    rw [pow_succ]; omega

theorem bottom {F : ℕ→Finset ℕ} (fit : Fits F) {x j : ℕ} (hx : x∈piece F (j+1)) : 2*3^j<x := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have h := mem_Icc.mp (fit j hz)
  omega

private theorem earlier {F : ℕ→Finset ℕ} (fit : Fits F) {x y i j : ℕ}
    (ix : x∈piece F i) (iy : y∈piece F j) (ij : i<j) : 2*x<y := by
  cases j with
  | zero => omega
  | succ j =>
    exact (Nat.mul_le_mul_left 2 ((top fit ix).2.trans (Nat.pow_le_pow_right (by decide) (by omega : i≤j)))).trans_lt (bottom fit iy)

theorem same_block {F : ℕ→Finset ℕ} (fit : Fits F) {x y z i j l : ℕ} (ix : x∈piece F i)
    (iy : y∈piece F j) (iz : z∈piece F l) (xy : x≤y) (yz : y≤z) (ap : x+z=2*y) : i=j ∧ j=l := by
  have ij : i≤j := by by_contra! h; have := earlier fit iy ix h; omega
  have jl : j=l := by
    apply le_antisymm
    · by_contra! h; have := earlier fit iz iy h; omega
    · by_contra! h; have := earlier fit iy iz h; omega
  subst l
  refine ⟨?_,rfl⟩
  apply le_antisymm ij
  by_contra! h
  cases j with
  | zero => omega
  | succ j =>
    have lo := bottom fit iy
    have hi := (top fit iz).2
    have prev := (top fit ix).2.trans (Nat.pow_le_pow_right (by decide) (by omega : i≤j))
    rw [pow_succ] at hi
    omega

private theorem free_piece {F : ℕ→Finset ℕ} {k : ℕ} (hk : 3≤k)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) (i : ℕ) :
    ((piece F i:Set ℕ)).IsAPOfLengthFree k := by
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  cases i with
  | zero =>
    have f := run 0 (by omega)
    have g := run 1 (by omega)
    simp [piece] at f g
    omega
  | succ j =>
    obtain ⟨x,hx,eq⟩ := mem_image.mp (run 0 (by omega))
    simp only [Nat.zero_mul,Nat.add_zero] at eq
    apply (free_iff (by omega) _).mp (safe j) x d hd
    intro t ht
    obtain ⟨y,hy,same⟩ := mem_image.mp (run t ht)
    exact (show x+t*d=y by omega) ▸ hy

theorem glued_free {F : ℕ→Finset ℕ} {k : ℕ} (hk : 3≤k) (fit : Fits F)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) : (glued F).IsAPOfLengthFree k := by
  classical
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  choose index loc using (fun i (hi : i<k) => (run i hi : ∃ j,a+i*d∈piece F j))
  let I (i : ℕ) := if hi : i<k then index i hi else 0
  have atI (i : ℕ) (hi : i<k) : a+i*d∈piece F (I i) := by simpa [I,hi] using loc i hi
  have tri (i : ℕ) (hi : i+2<k) : I i=I (i+1) ∧ I (i+1)=I (i+2) := by
    apply same_block fit (atI i (by omega)) (atI (i+1) (by omega)) (atI (i+2) hi)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
    · ring
  have both (i : ℕ) (hi : i+1<k) : I i=I 0 ∧ I (i+1)=I 0 := by
    induction i with
    | zero => exact ⟨rfl,(tri 0 (by omega)).1.symm⟩
    | succ j ih =>
      have prev := (ih (by omega)).2
      exact ⟨prev,(tri j (by omega)).2.symm.trans prev⟩
  apply (free_iff (by omega) _).mp (free_piece hk safe (I 0)) a d hd
  intro i hi
  cases i with
  | zero => exact atI 0 (by omega)
  | succ j =>
    have e := (both j hi).2
    exact e ▸ atI (j+1) hi

#print axioms glued_free
end Erdos142TernaryAssembly
