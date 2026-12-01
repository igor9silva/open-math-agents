import DistribuicaoDasDuasSobras

/-! A window of complete rows contains its baseline number of sites plus
at most one further site for each of the two marked rows it contains. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 2200000

def mark (v K x : ℕ) : ℕ := if v≤x ∧ x<v+K then 1 else 0

theorem mark_succ (v K x : ℕ) :
    mark v (K+1) x = mark v K x + (if x=v+K then 1 else 0) := by
  unfold mark
  split_ifs <;> omega

theorem marked_budget {p R a b : ℕ} {H : Finset ℕ}
    (quota : ∀ i,(rowHoles p i H).card ≤ rowQuota R a b i) (v K : ℕ) :
    (window p v K H).card ≤ K+mark v K a+mark v K b := by
  induction K with
  | zero => simp [window,mark]
  | succ K ih =>
    have incl : window p v (K+1) H ⊆ window p v K H ∪ rowHoles p (v+K) H := by
      intro x hx
      obtain ⟨mem,loc⟩ := mem_inter.mp hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp loc
      by_cases early : x≤(v+K)*p
      · exact mem_union_left _ (mem_inter.mpr ⟨mem,mem_Icc.mpr ⟨lo,early⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem,mem_Icc.mpr ⟨by omega,by simpa only [Nat.add_assoc] using hi⟩⟩)
    have cost := (card_le_card incl).trans (card_union_le ..)
    have q := quota (v+K)
    unfold rowQuota at q
    rw [mark_succ,mark_succ]
    have baseline : (if v+K<R then 1 else 0) ≤ (1 : ℕ) := by split <;> decide
    omega

theorem unmarked_single {p R N a b i : ℕ} {H : Finset ℕ} (pp : 0<p) (room : R*p≤N)
    (hit : hits p N H) (quota : ∀ i,(rowHoles p i H).card ≤ rowQuota R a b i)
    (inside : i<R) (na : i≠a) (nb : i≠b) : (rowHoles p i H).card=1 := by
  have pos := card_pos.mpr (row_nonempty pp room inside hit)
  have q := quota i
  simp only [rowQuota,if_pos inside,if_neg (Ne.symm na),if_neg (Ne.symm nb),Nat.add_zero] at q
  omega

#print axioms marked_budget
end Erdos142DomainProof
