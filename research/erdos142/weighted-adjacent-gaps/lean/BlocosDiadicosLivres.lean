import Erdos142Product
import EscalasBehrend

/-! Dyadic blocks for progressions of length at least four. Place each extremizer for [1,2^j] in (3·2^j,4·2^j]. No four-term progression can cross between blocks. -/
namespace Erdos142DyadicAssembly
open Finset Erdos142Seven ProgressionProduct
set_option maxHeartbeats 1900000

def piece (F : ℕ→Finset ℕ) : ℕ→Finset ℕ
  | 0 => Icc 1 2
  | j+1 => (F j).image (fun x => 3*2^j+x)

def glued (F : ℕ→Finset ℕ) : Set ℕ := {x | ∃ j,x∈piece F j}
def Fits (F : ℕ→Finset ℕ) := ∀ j,F j⊆Icc 1 (2^j)

theorem top {F : ℕ→Finset ℕ} (fit : Fits F) {x i : ℕ} (hx : x∈piece F i) : 0<x ∧ x≤2*2^i := by
  cases i with
  | zero =>
    have room := mem_Icc.mp hx
    simp only [pow_zero,Nat.mul_one]
    omega
  | succ j =>
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have h := mem_Icc.mp (fit j hz)
    rw [pow_succ]; omega

theorem bottom {F : ℕ→Finset ℕ} (fit : Fits F) {x j : ℕ} (hx : x∈piece F (j+1)) : 3*2^j<x := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have h := mem_Icc.mp (fit j hz)
  omega


private theorem previous {F : ℕ→Finset ℕ} (fit : Fits F) {x i j : ℕ}
    (hx : x∈piece F i) (lt : i < j+1) : x ≤ 2*2^j :=
  (top fit hx).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem index_order {F : ℕ→Finset ℕ} (fit : Fits F) {x y i j : ℕ}
    (hx : x∈piece F i) (hy : y∈piece F j) (xy : x ≤ y) : i ≤ j := by
  by_contra! rev
  cases i with
  | zero => omega
  | succ i =>
    have before := previous fit hy rev
    have after := bottom fit hx
    omega

theorem same_four {F : ℕ→Finset ℕ} (fit : Fits F) {x d a b c t : ℕ}
    (ha : x∈piece F a) (hb : x+d∈piece F b) (hc : x+2*d∈piece F c)
    (ht : x+3*d∈piece F t) : a=b ∧ b=c ∧ c=t := by
  have ab := index_order fit ha hb (by omega)
  have bc := index_order fit hb hc (by omega)
  have ct := index_order fit hc ht (by omega)
  cases t with
  | zero => omega
  | succ j =>
    have bt := bottom fit ht
    have tt := (top fit ht).2
    rw [pow_succ] at tt
    have ct' : c=j+1 := by
      by_contra ne
      have before := previous fit hc (by omega : c < j+1)
      omega
    subst c
    have cc := bottom fit hc
    have bc' : b=j+1 := by
      by_contra ne
      have before := previous fit hb (by omega : b < j+1)
      omega
    subst b
    have bb := bottom fit hb
    have ab' : a=j+1 := by
      by_contra ne
      have before := previous fit ha (by omega : a < j+1)
      omega
    omega
private theorem free_piece {F : ℕ→Finset ℕ} {k : ℕ} (hk : 4≤k)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) (i : ℕ) :
    ((piece F i:Set ℕ)).IsAPOfLengthFree k := by
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  cases i with
  | zero =>
    have f := run 0 (by omega)
    have g := run 2 (by omega)
    simp [piece] at f g
    omega
  | succ j =>
    obtain ⟨x,hx,eq⟩ := mem_image.mp (run 0 (by omega))
    simp only [Nat.zero_mul,Nat.add_zero] at eq
    apply (free_iff (by omega) _).mp (safe j) x d hd
    intro t ht
    obtain ⟨y,hy,same⟩ := mem_image.mp (run t ht)
    exact (show x+t*d=y by omega) ▸ hy

theorem glued_free {F : ℕ→Finset ℕ} {k : ℕ} (hk : 4≤k) (fit : Fits F)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) : (glued F).IsAPOfLengthFree k := by
  classical
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  choose index loc using (fun i (hi : i<k) => (run i hi : ∃ j,a+i*d∈piece F j))
  let I (i : ℕ) := if hi : i<k then index i hi else 0
  have atI (i : ℕ) (hi : i<k) : a+i*d∈piece F (I i) := by simpa [I,hi] using loc i hi

  have quad (i : ℕ) (hi : i+3 < k) : I i=I (i+1) ∧ I (i+1)=I (i+2) ∧ I (i+2)=I (i+3) := by
    apply same_four (x:=a+i*d) (d:=d) fit (atI i (by omega))
    · convert atI (i+1) (by omega) using 1 <;> ring
    · convert atI (i+2) (by omega) using 1 <;> ring
    · convert atI (i+3) hi using 1 <;> ring
  have same (i : ℕ) (hi : i < k) : I i=I 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have start := quad 0 (by omega)
      match i with
      | 0 => rfl
      | 1 => exact start.1.symm
      | 2 => exact start.2.1.symm.trans start.1.symm
      | j+3 => exact (quad j hi).2.2.symm.trans (ih (j+2) (by omega) (by omega))
  apply (free_iff (by omega) _).mp (free_piece hk safe (I 0)) a d hd
  intro i hi; exact same i hi ▸ atI i hi

#print axioms glued_free
end Erdos142DyadicAssembly
