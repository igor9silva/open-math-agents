import NormalizaUmPontoDoQuarto101
import Representantes101

/-! Fifty distinct extremal examples with exactly one site in the fixed
quartic coset. Exhaustion of the two normalized examples implies exhaustion
of all fifty, without using the unrestricted classification. -/
namespace Erdos142SingleModels
open Finset Erdos142DenseHalves Erdos142Reduction Erdos142SingleQuarticSite
open Erdos142Classes (representative)
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2600000
set_option maxRecDepth 90000

def firstSet := pull (representative 12) 67 2 (by decide)
def secondSet := pull (representative 12) 20 78 (by decide)

theorem data_ : Q∩firstSet={8} ∧ Q∩secondSet={8} ∧ firstSet≠secondSet := by decide +kernel

theorem examples : firstSet.card=31 ∧ Free firstSet ∧ secondSet.card=31 ∧ Free secondSet :=
  ⟨(card_map _).trans (Erdos142Classes.size 12), free_pull _ (Erdos142Classes.free 12) _ _ _,
   (card_map _).trans (Erdos142Classes.size 12), free_pull _ (Erdos142Classes.free 12) _ _ _⟩

def actions (S : Finset K) := quarter.image (fun r => dilate r S)
def catalogue := actions firstSet ∪ actions secondSet

private theorem invertible : ∀r : K,r∈quarter → r≠0 ∧ r⁻¹∈quarter := by decide +kernel

theorem as_pull (A : Finset K) (r : K) (nz : r≠0) :
    dilate r A=pull A r⁻¹ 0 (inv_ne_zero nz) := by
  ext x
  rw [mem_pull,add_zero]
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa [←mul_assoc,nz] using hy
  · intro hx
    exact mem_image.mpr ⟨_,hx,by simp [←mul_assoc,nz]⟩

private theorem inverse (A : Finset K) (r : K) (nz : r≠0) : dilate r⁻¹ (dilate r A)=A := by
  simp [dilate,image_image,Function.comp_def,←mul_assoc,nz]

private theorem marked {S : Finset K} (one : Q∩S={8}) {r : K} (hr : r∈quarter) :
    Q∩dilate r S={r*8} := by rw [equivariant r hr,one]; exact image_singleton _ _

private theorem separate : Disjoint (actions firstSet) (actions secondSet) := by
  apply disjoint_left.mpr
  intro D h₁ h₂
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h₁
  obtain ⟨s,hs,same⟩ := mem_image.mp h₂
  have eq := congrArg (fun S : Finset K => Q∩S) same
  change Q∩dilate s secondSet=Q∩dilate r firstSet at eq
  rw [marked data_.2.1 hs,marked data_.1 hr] at eq
  obtain rfl : s=r := mul_right_cancel₀ (by decide : (8:K)≠0) (singleton_inj.mp eq)
  have both := congrArg (dilate s⁻¹) same
  rw [inverse _ _ (invertible _ hs).1,inverse _ _ (invertible _ hs).1] at both
  exact data_.2.2 both.symm

theorem fifty : catalogue.card=50 := by
  have count {S : Finset K} (h : Q∩S={8}) : (actions S).card=25 := by
    rw [actions,card_image_of_injOn (distinct_copies h)]
    decide
  rw [catalogue,card_union_of_disjoint separate,count data_.1,count data_.2.1]

def valid (A : Finset K) : Prop := A.card=31 ∧ Free A ∧ (Q∩A).card=1

theorem valid_of_mem {A : Finset K} (inside : A∈catalogue) : valid A := by
  have go {S : Finset K} (size : S.card=31) (free : Free S) (one : Q∩S={8})
      (hs : A∈actions S) : valid A := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    have nz := (invertible _ hr).1
    refine ⟨?_,?_,by rw [marked one hr,card_singleton]⟩
    · rw [as_pull _ _ nz,pull,card_map,size]
    · rw [as_pull _ _ nz]
      exact free_pull _ free _ _ _
  rcases mem_union.mp inside with left|right
  · exact go examples.1 examples.2.1 data_.1 left
  · exact go examples.2.2.1 examples.2.2.2 data_.2.1 right

theorem recover (A : Finset K) (one : (Q∩A).card=1)
    (identified : ∀r∈quarter,Q∩dilate r A={8} → dilate r A=firstSet ∨ dilate r A=secondSet) :
    A∈catalogue := by
  obtain ⟨r,⟨hr,normalized⟩,_⟩ := unique_frame A one
  obtain ⟨nz,invMem⟩ := invertible r hr
  have member {S : Finset K} (eq : dilate r A=S) : A∈actions S :=
    mem_image.mpr ⟨r⁻¹,invMem,by rw [←eq,inverse _ _ nz]⟩
  exact mem_union.mpr ((identified r hr normalized).imp member member)

def normalizedCensus : Prop := ∀B : Finset K, B.card=31 → Free B → Q∩B={8} →
    B=firstSet ∨ B=secondSet

theorem all_of_census (complete : normalizedCensus) (A : Finset K) : valid A ↔ A∈catalogue := by
  refine ⟨?_,valid_of_mem⟩
  rintro ⟨size,free,single⟩
  apply recover A single
  intro r hr eq
  have nz := (invertible _ hr).1
  apply complete _ _ _ eq
  · rw [as_pull _ _ nz,pull,card_map,size]
  · rw [as_pull _ _ nz]
    exact free_pull _ free _ _ _

#print axioms fifty
#print axioms valid_of_mem
#print axioms all_of_census
end Erdos142SingleModels
