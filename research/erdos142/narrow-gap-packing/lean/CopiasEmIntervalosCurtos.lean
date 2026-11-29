import Erdos142Product
import Seven

/-! Long progressions cannot cross the gaps between copies of a free set
when the resulting common step exceeds the diameter divided by k−1. -/
namespace Erdos142NarrowGaps
open Finset ProgressionProduct
set_option maxHeartbeats 2400000

theorem multicopy_lower {k p L : ℕ} (hp : 1 ≤ p) (hL : 0 < L) (hk : 5*p ≤ k) :
    p*r k (4*L) ≤ r k ((5*p-1)*L) := by
  classical
  obtain ⟨S,room,free,size⟩ := extremizer (k:=k) (by omega) (4*L)
  let block (t : ℕ) := S.image (fun y => 5*L*t+y)
  let A := (range p).biUnion block
  have interval {t x : ℕ} (h : x∈block t) : 5*L*t < x ∧ x ≤ 5*L*t+4*L := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h; have ar := mem_Icc.mp (room hz); omega
  have separated {t u x y : ℕ} (hx : x∈block t) (hy : y∈block u) (tu : t<u) : x+L<y := by
    have xx := (interval hx).2; have yy := (interval hy).1
    have mul := Nat.mul_le_mul_left (5*L) (show t+1 ≤ u by omega)
    rw [Nat.mul_add,Nat.mul_one] at mul
    omega
  have dis : ∀ i∈range p,∀ j∈range p,i≠j → Disjoint (block i) (block j) := by
    intro i _ j _ ne; apply disjoint_left.mpr; intro x hx hy
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := separated hx hy lt; omega
    · have := separated hy hx gt; omega
  have card : A.card=p*S.card := by
    change ((range p).biUnion block).card=_
    rw [card_biUnion (fun i hi j hj h => dis i hi j hj h)]
    have each (i : ℕ) : (block i).card=S.card := card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
    simp [each]
  have location : A ⊆ Icc 1 ((5*p-1)*L) := by
    intro x hx
    obtain ⟨t,ht,mem⟩ := mem_biUnion.mp hx
    have lt := mem_range.mp ht
    have ar := interval mem
    have m := Nat.mul_le_mul_left (5*L) (show t+1 ≤ p by omega)
    rw [Nat.mul_add,Nat.mul_one] at m
    have e : (5*p-1)*L+L=5*L*p := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,show 5*p-1+1=5*p by omega]; ring
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have safe : (A:Set ℕ).IsAPOfLengthFree k := by
    apply (Erdos142Seven.free_iff (by omega) _).mpr
    intro a d hd run
    have lo := (mem_Icc.mp (location (run 0 (by omega)))).1
    have hi := (mem_Icc.mp (location (run (k-1) (by omega)))).2
    simp only [Nat.zero_mul,Nat.add_zero] at lo
    have small : d ≤ L := by
      by_contra! big
      have sz := Nat.mul_le_mul (show 5*p-1 ≤ k-1 by omega) (show L ≤ d by omega)
      omega
    obtain ⟨t,ht,mem⟩ := mem_biUnion.mp (run 0 (by omega))
    simp only [Nat.zero_mul,Nat.add_zero] at mem
    have stays (i : ℕ) (limit : i<k) : a+i*d∈block t := by
      induction i with
      | zero => simpa using mem
      | succ i ih =>
        have prev := ih (by omega)
        obtain ⟨u,_,next⟩ := mem_biUnion.mp (run (i+1) limit)
        have add : a+(i+1)*d=a+i*d+d := by ring
        rcases lt_trichotomy t u with h|h|h
        · have := separated prev next h; omega
        · rwa [h]
        · have := separated next prev h; omega
    obtain ⟨z,hz,eq⟩ := mem_image.mp mem
    apply (Erdos142Seven.free_iff (by omega) _).mp free z d hd
    intro i hi
    obtain ⟨y,hy,e⟩ := mem_image.mp (stays i hi)
    exact (show z+i*d=y by omega) ▸ hy
  have cap := card_le_maxCard location safe
  rwa [card,size] at cap

#print axioms multicopy_lower
end Erdos142NarrowGaps
