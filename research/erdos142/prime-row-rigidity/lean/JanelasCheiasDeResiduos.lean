import DivisoresForaDaColuna

namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 1800000

theorem full_residues {p d N start : ℕ} (p1 : 1 ≤ p) (d1 : 0 < d) (end_ : start+p*d ≤ N)
    {H : Finset ℕ} (hit : hits p N H) :
    ((H ∩ Icc (start+1) (start+p*d)).image (fun x => x%d))=range d := by
  classical
  let f (i : ℕ) := (start+1+i)%d
  have inject : Set.InjOn f (range d:Set ℕ) := by
    intro a ha b hb eq
    exact (Nat.ModEq.add_left_cancel' (start+1) (show start+1+a ≡ start+1+b [MOD d] from eq)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  let B := (H ∩ Icc (start+1) (start+p*d)).image (fun x => x%d)
  have sub : (range d).image f ⊆ B := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have inside := mem_range.mp hi
    have dec := congrArg (·*d) (show p-1+1=p by omega)
    simp only [Nat.add_mul,one_mul] at dec
    have good : valid p N (start+1+i,d) := by
      change 1 ≤ start+1+i ∧ 0 < d ∧ start+1+i+(p-1)*d ≤ N
      omega
    obtain ⟨t,tl,hh⟩ := hit (start+1+i,d) good
    have reach := Nat.mul_le_mul_right d (show t ≤ p-1 by omega)
    refine mem_image.mpr ⟨start+1+i+t*d,mem_inter.mpr ⟨hh,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
    simp [f,Nat.add_mod]
  have sub2 : B ⊆ range d := by
    intro y hy; obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ d1)
  apply eq_of_subset_of_card_le sub2
  simpa only [card_image_of_injOn inject] using card_le_card sub

theorem sliding_congruence {L : ℕ} (x : ℕ → ℕ)
    (full : ∀ i d,0 < d → i+d ≤ L →
      (range d).image (fun t => x (i+t)%d)=range d)
    {i d : ℕ} (dp : 0 < d) (end_ : i+d < L) : x i ≡ x (i+d) [MOD d] := by
  have left := full i d dp (by omega)
  have right := full (i+1) d dp (by omega)
  have inj : Set.InjOn (fun t => x (i+t)%d) (range d:Set ℕ) := card_image_iff.mp (by rw [left])
  have zero : x i%d∈(range d).image (fun t => x (i+1+t)%d) := by
    rw [right]; exact mem_range.mpr (Nat.mod_lt _ dp)
  obtain ⟨v,hv,eq⟩ := mem_image.mp zero
  have le := mem_range.mp hv
  have last : v+1=d := by
    by_contra ne
    have val : x (i+(v+1))%d=x (i+0)%d := by simpa only [show i+(v+1)=i+1+v by omega,Nat.add_zero] using eq
    have bad := inj (mem_range.mpr (by omega : v+1 < d)) (mem_range.mpr dp) val
    omega
  change x i%d=x (i+d)%d
  simpa only [show i+1+v=i+d by omega] using eq.symm

theorem column_congruence {base p L : ℕ} (col : ℕ → ℕ)
    (full : ∀ i d,0 < d → i+d ≤ L →
      (range d).image (fun t => ((base+(i+t))*p+col (i+t))%d)=range d)
    {i d : ℕ} (dp : 0 < d) (end_ : i+d < L) : col i ≡ col (i+d) [MOD d] := by
  let x (t : ℕ) := (base+t)*p+col t
  have eq := sliding_congruence x full dp end_
  have cancel : (base+i)*p ≡ (base+(i+d))*p [MOD d] := by
    apply Nat.ModEq.mul_right p
    change (base+i)%d=(base+(i+d))%d
    rw [show base+(i+d)=base+i+d by omega,Nat.add_mod_right]
  exact cancel.add_left_cancel eq

#print axioms full_residues
#print axioms column_congruence
end Erdos142PrimeRigidity
