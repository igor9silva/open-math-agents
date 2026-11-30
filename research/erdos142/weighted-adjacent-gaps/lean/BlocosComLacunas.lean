import Erdos142Product
import EscalasBehrend

/-! For long progressions a narrow gap suffices to separate two arbitrarily
wide occupied blocks. A step crossing the gap would make the entire
progression longer than the final endpoint. -/
namespace Erdos142NarrowGaps
open Finset Erdos142Seven ProgressionProduct
set_option maxHeartbeats 2500000

def piece (b : ℕ) (F : ℕ→Finset ℕ) : ℕ→Finset ℕ
  | 0 => Icc 1 (b+1)
  | j+1 => (F j).image (fun x => (b+2)*2^j+x)
def unionSet (b : ℕ) (F : ℕ→Finset ℕ) : Set ℕ := {x | ∃ j,x∈piece b F j}
def Fits (b : ℕ) (F : ℕ→Finset ℕ) := ∀ j,F j⊆Icc 1 (b*2^j)

theorem top {b : ℕ} {F : ℕ→Finset ℕ} (fit : Fits b F) {x i : ℕ} (hx : x∈piece b F i) :
    0 < x ∧ x ≤ (b+1)*2^i := by
  cases i with
  | zero =>
    have t := mem_Icc.mp hx
    exact ⟨by omega,by simpa only [pow_zero,Nat.mul_one] using t.2⟩
  | succ j =>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have room := mem_Icc.mp (fit j ha)
    have id : (b+1)*2^(j+1)=(b+2)*2^j+b*2^j := by rw [pow_succ]; ring
    omega

theorem bottom {b : ℕ} {F : ℕ→Finset ℕ} (fit : Fits b F) {x j : ℕ} (hx : x∈piece b F (j+1)) :
    (b+2)*2^j < x := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; have := (mem_Icc.mp (fit j ha)).1; omega

theorem previous {b : ℕ} {F : ℕ→Finset ℕ} (fit : Fits b F) {x i j : ℕ}
    (hx : x∈piece b F i) (lt : i < j+1) : x ≤ (b+1)*2^j :=
  (top fit hx).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem index_order {b : ℕ} {F : ℕ→Finset ℕ} (fit : Fits b F) {x y i j : ℕ}
    (hx : x∈piece b F i) (hy : y∈piece b F j) (xy : x ≤ y) : i ≤ j := by
  by_contra! rev
  cases i with
  | zero => omega
  | succ i =>
    have before := previous fit hy rev
    have after := bottom fit hx
    have more : (b+1)*2^i ≤ (b+2)*2^i := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem free_piece {b k : ℕ} {F : ℕ→Finset ℕ} (hk : 2*(b+1)+1 ≤ k)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) (i : ℕ) : ((piece b F i:Set ℕ)).IsAPOfLengthFree k := by
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  cases i with
  | zero =>
    have lo := (mem_Icc.mp (run 0 (by omega))).1
    have hi := (mem_Icc.mp (run (k-1) (by omega))).2
    have far := Nat.mul_le_mul_left (k-1) (show 1 ≤ d by omega)
    simp only [Nat.mul_one,Nat.zero_mul,Nat.add_zero] at far lo
    omega
  | succ j =>
    obtain ⟨x,hx,eq⟩ := mem_image.mp (run 0 (by omega))
    simp only [Nat.zero_mul,Nat.add_zero] at eq
    apply (free_iff (by omega) _).mp (safe j) x d hd
    intro t ht
    obtain ⟨y,hy,same⟩ := mem_image.mp (run t ht)
    exact (show x+t*d=y by omega) ▸ hy

theorem union_free {b k : ℕ} {F : ℕ→Finset ℕ} (hk : 2*(b+1)+1 ≤ k) (fit : Fits b F)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) : (unionSet b F).IsAPOfLengthFree k := by
  classical
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  choose J hJ using (fun i (hi : i<k) => (run i hi : ∃ j,a+i*d∈piece b F j))
  let I (i : ℕ) := if hi : i<k then J i hi else 0
  have loc i (hi : i<k) : a+i*d∈piece b F (I i) := by simpa [I,hi] using hJ i hi
  let last := k-1
  have lk : last<k := by dsimp [last]; omega
  have mono {i j : ℕ} (ij : i≤j) (jk : j<k) : I i ≤ I j :=
    index_order fit (loc i (by omega)) (loc j jk) (Nat.add_le_add_left (Nat.mul_le_mul_right d ij) a)
  have bound i (hi : i<k) : I i ≤ I last := mono (by dsimp [last]; omega) lk
  have constant : ∀ i<k,I i=I last := by
    cases ee : I last with
    | zero => intro i hi; have := bound i hi; omega
    | succ j =>
      have endpt := loc last lk
      rw [ee] at endpt
      have high := (top fit endpt).2
      have al := (top fit (loc 0 (by omega))).1
      simp only [Nat.zero_mul,Nat.add_zero] at al
      have small : d ≤ 2^j := by
        by_contra! big
        have dl : 2*(b+1)*(2^j+1) ≤ last*d := Nat.mul_le_mul (by dsimp [last]; omega) big
        have id : 2*(b+1)*(2^j+1)=(b+1)*2^(j+1)+2*(b+1) := by rw [pow_succ]; ring
        omega
      have first : I 0=j+1 := by
        by_contra no
        have never (i : ℕ) (hi : i<k) : I i≠j+1 := by
          induction i with
          | zero => exact no
          | succ i ih =>
            have earlier := previous fit (loc i (by omega)) (by have h:=bound i (by omega); have n:=ih (by omega); omega : I i<j+1)
            intro same
            have point := loc (i+1) hi
            rw [same] at point
            have later := bottom fit point
            have add : a+(i+1)*d=a+i*d+d := by ring
            have gap : (b+2)*2^j=(b+1)*2^j+2^j := by ring
            omega
        exact never last lk ee
      intro i hi
      have low := mono (Nat.zero_le i) hi
      have high' := bound i hi
      omega
  apply (free_iff (by omega) _).mp (free_piece hk safe (I last)) a d hd
  intro i hi; exact constant i hi ▸ loc i hi

#print axioms union_free
end Erdos142NarrowGaps
