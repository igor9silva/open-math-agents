import MetadeDensaModulo101
import CustoDosPerfisAteDez101

/-! Four arbitrary classes of size 25 partitioning a punctured 101-element field
have a common affine placement displaying one of three restricted occupancy profiles.
No progression-free assumption and no multiplicative symmetry are needed. -/
namespace Erdos142FourClasses
open Finset Erdos142DenseHalves Erdos142AffineMoments
open Erdos142QuarterCost (countAt cost)
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

structure Partition where
  h : K
  b₀ : Finset K
  b₁ : Finset K
  b₂ : Finset K
  b₃ : Finset K
  size₀ : b₀.card=25
  size₁ : b₁.card=25
  size₂ : b₂.card=25
  size₃ : b₃.card=25
  d₀₁ : Disjoint b₀ b₁
  d₀₂ : Disjoint b₀ b₂
  d₀₃ : Disjoint b₀ b₃
  d₁₂ : Disjoint b₁ b₂
  d₁₃ : Disjoint b₁ b₃
  d₂₃ : Disjoint b₂ b₃
  covers : b₀∪b₁∪b₂∪b₃=univ.erase h

def RangeProfile (a b c d : ℕ) : Prop :=
  (11≤a ∨ 11≤b ∨ 11≤c ∨ 11≤d) ∨ (a≤4 ∨ b≤4 ∨ c≤4 ∨ d≤4) ∨
  ((a=5 ∨ b=5 ∨ c=5 ∨ d=5) ∧ 2≤countAt 10 a b c d)
instance (a b c d : ℕ) : Decidable (RangeProfile a b c d) := by unfold RangeProfile;infer_instance

private theorem finite_cost : ∀ i j k l : Fin 6,
    let a:=i.val+5; let b:=j.val+5; let c:=k.val+5; let d:=l.val+5
    a+b+c+d=30 ∨ a+b+c+d=31 → ¬RangeProfile a b c d →
      64-2*((a:ℤ)+b+c+d) ≤ cost a b c d := by decide +kernel

private theorem profile_cost {a b c d : ℕ} (sum : a+b+c+d=30 ∨ a+b+c+d=31)
    (none : ¬RangeProfile a b c d) : 64-2*((a:ℤ)+b+c+d) ≤ cost a b c d := by
  have limits : (5≤a ∧ a≤10) ∧ (5≤b ∧ b≤10) ∧ (5≤c ∧ c≤10) ∧ (5≤d ∧ d≤10) := by
    unfold RangeProfile at none
    omega
  obtain ⟨⟨a₀,a₁⟩,⟨b₀,b₁⟩,⟨c₀,c₁⟩,d₀,d₁⟩:=limits
  have checked := finite_cost ⟨a-5,by omega⟩ ⟨b-5,by omega⟩ ⟨c-5,by omega⟩ ⟨d-5,by omega⟩
  simpa only [Nat.sub_add_cancel a₀,Nat.sub_add_cancel b₀,Nat.sub_add_cancel c₀,Nat.sub_add_cancel d₀]
    using checked (by simpa only [Nat.sub_add_cancel a₀,Nat.sub_add_cancel b₀,Nat.sub_add_cancel c₀,Nat.sub_add_cancel d₀] using sum)
      (by simpa only [Nat.sub_add_cancel a₀,Nat.sub_add_cancel b₀,Nat.sub_add_cancel c₀,Nat.sub_add_cancel d₀] using none)

theorem partition_total (D : Partition) (B : Finset K) (size : B.card=31) :
    (D.b₀∩B).card+(D.b₁∩B).card+(D.b₂∩B).card+(D.b₃∩B).card=30 ∨
    (D.b₀∩B).card+(D.b₁∩B).card+(D.b₂∩B).card+(D.b₃∩B).card=31 := by
  have joined (S T : Finset K) (sep : Disjoint S T) :
      (S∩B).card+(T∩B).card=((S∪T)∩B).card := by
    have d : Disjoint (S∩B) (T∩B) := disjoint_left.mpr (fun _ x y =>
      disjoint_left.mp sep (mem_inter.mp x).1 (mem_inter.mp y).1)
    rw [←card_union_of_disjoint d]
    congr 1
    ext x
    simp only [mem_union,mem_inter]
    tauto
  rw [joined _ _ D.d₀₁,joined _ _ (disjoint_union_left.mpr ⟨D.d₀₂,D.d₁₂⟩),
      joined _ _ (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨D.d₀₃,D.d₁₃⟩,D.d₂₃⟩),D.covers]
  have setEq : univ.erase D.h ∩ B=B.erase D.h := by ext x;simp
  rw [setEq]
  by_cases present : D.h∈B
  · left;rw [card_erase_of_mem present,size]
  · right;rw [erase_eq_of_notMem present,size]

private theorem pair_total (A S T : Finset K) (a : A.card=31) (s : S.card=25) (t : T.card=25)
    (d : Disjoint S T) : total (fun p=>(9-load A S p)*(9-load A T p))=4350 := by
  have expand (p : K×K) : (9-load A S p)*(9-load A T p)=
      (81-9*load A S p-9*load A T p)+load A S p*load A T p := by ring
  simp only [expand,total_add,total_sub,total_scale,total_const,first,mixed A S T d]
  norm_num [a,s,t,ZMod.card]

def Deficit (a b c d : ℕ) : Prop := cost a b c d < 64-2*((a:ℤ)+b+c+d)

theorem affine_deficit (D : Partition) (A : Finset K) (size : A.card=31) :
    ∃ u v : K, ∃ nz : u≠0, let B:=pull A u v nz
      Deficit (D.b₀∩B).card (D.b₁∩B).card (D.b₂∩B).card (D.b₃∩B).card := by
  by_contra absent
  have localBound (u v : K) (nz : u≠0) :
      64-2*(load A D.b₀ (u,v)+load A D.b₁ (u,v)+load A D.b₂ (u,v)+load A D.b₃ (u,v)) ≤
        cost (load A D.b₀ (u,v)) (load A D.b₁ (u,v)) (load A D.b₂ (u,v)) (load A D.b₃ (u,v)) := by
    simp only [load_card _ _ _ _ nz]
    apply le_of_not_gt
    exact fun yes=>absent ⟨u,v,nz,yes⟩
  have compared := sum_le_sum (s:=(univ:Finset K).erase 0)
    (fun u hu=>sum_le_sum (s:=(univ:Finset K)) (fun v _=>localBound u v (mem_erase.mp hu).1))
  change total (fun p=>64-2*(load A D.b₀ p+load A D.b₁ p+load A D.b₂ p+load A D.b₃ p)) ≤
    total (fun p=>cost (load A D.b₀ p) (load A D.b₁ p) (load A D.b₂ p) (load A D.b₃ p)) at compared
  simp only [cost,total_sub,total_add,total_scale,total_const,first,
    pair_total A _ _ size D.size₀ D.size₁ D.d₀₁,pair_total A _ _ size D.size₀ D.size₂ D.d₀₂,
    pair_total A _ _ size D.size₀ D.size₃ D.d₀₃,pair_total A _ _ size D.size₁ D.size₂ D.d₁₂,
    pair_total A _ _ size D.size₁ D.size₃ D.d₁₃,pair_total A _ _ size D.size₂ D.size₃ D.d₂₃] at compared
  norm_num [D.size₀,D.size₁,D.size₂,D.size₃,size,ZMod.card] at compared

theorem affine_profile (D : Partition) (A : Finset K) (size : A.card=31) :
    ∃ u v : K, ∃ nz : u≠0, let B:=pull A u v nz
      RangeProfile (D.b₀∩B).card (D.b₁∩B).card (D.b₂∩B).card (D.b₃∩B).card := by
  obtain ⟨u,v,nz,gap⟩ := affine_deficit D A size
  refine ⟨u,v,nz,?_⟩
  by_contra miss
  have h := profile_cost (partition_total D (pull A u v nz) ((card_map _).trans size)) miss
  exact (not_lt_of_ge h) gap

#print axioms affine_deficit
#print axioms affine_profile
end Erdos142FourClasses
