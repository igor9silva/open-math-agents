import Reducao101
import JanelasSegundoMomento

/-! Two opposite half-templates, each split into two multiplicative quartic cosets.
An affine second moment forces an unusually dense half and a dense quarter inside it. -/
namespace Erdos142DenseHalves
open Finset Erdos142Reduction Erdos142AffineMoments
abbrev K := ZMod 101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 1700000

def quarter : Finset K := {1,5,16,19,24,25,31,36,37,52,54,56,58,68,71,78,79,80,81,84,87,88,92,95,97}
def dilate (r : K) (S : Finset K) := S.image (r*·)
def half := quarter ∪ dilate 4 quarter
def other := dilate 2 half

theorem template_facts : half.card=50 ∧ other.card=50 ∧ Disjoint half other ∧
    Disjoint quarter (dilate 4 quarter) ∧ dilate 4 half=half := by decide +kernel

def affine (u v : K) (nz : u≠0) : K≃K := (Equiv.mulLeft₀ u nz).trans (Equiv.addRight v)
def pull (A : Finset K) (u v : K) (nz : u≠0) := A.map (affine u v nz).symm.toEmbedding

theorem mem_pull (A : Finset K) (u v : K) (nz : u≠0) (i : K) :
    i∈pull A u v nz ↔ u*i+v∈A := Finset.mem_map_equiv

theorem free_pull (A : Finset K) (safe : Free A) (u v : K) (nz : u≠0) : Free (pull A u v nz) := by
  intro a d nonzero bad
  obtain ⟨h0,h1,h2,h3⟩:=bad
  apply safe (u*a+v) (u*d) (mul_ne_zero nz nonzero)
  refine ⟨(mem_pull _ _ _ _ _).mp h0,?_,?_,?_⟩
  · convert (mem_pull _ _ _ _ _).mp h1 using 1 <;> ring
  · convert (mem_pull _ _ _ _ _).mp h2 using 1 <;> ring
  · convert (mem_pull _ _ _ _ _).mp h3 using 1 <;> ring

theorem load_card (A S : Finset K) (u v : K) (nz : u≠0) :
    load A S (u,v)=((S∩pull A u v nz).card:ℤ) := by
  rw [load_count]
  congr 2
  ext i
  simp only [mem_filter,mem_inter,mem_pull]

theorem load_dilate (A S : Finset K) (r : K) (nr : r≠0) (u v : K) :
    load A (dilate r S) (u,v)=load A S (u*r,v) := by
  have inj : Function.Injective (fun x : K => r*x) := (Equiv.mulLeft₀ r nr).injective
  simp only [load_count,dilate,filter_image,card_image_of_injective _ inj,mul_assoc]

theorem overlap_dilate (A S : Finset K) (r : K) (nr : r≠0) :
    (S∩pull A r 0 nr).card=((dilate r S)∩A).card := by
  have id:=load_dilate A S r nr 1 0
  simp only [one_mul,load_count,add_zero] at id
  have hs : S.filter (fun i => r*i∈A)=S∩pull A r 0 nr := by
    ext i;simp [mem_pull]
  have ht : (dilate r S).filter (fun i => i∈A)=(dilate r S)∩A := by ext i;simp
  rw [hs,ht] at id
  exact_mod_cast id.symm

/-- The strict inequality is the exact comparison from the two-window second moment. -/
theorem dense_half {m k : ℕ}
    (gap : (101:ℤ)*100*((k:ℤ)-1)*((k:ℤ)-1)+50*50*(m:ℤ)*((m:ℤ)-1) <
      100*(m:ℤ)*(50*((k:ℤ)-1)+50*((k:ℤ)-1))) (A : Finset K) (sz : A.card=m) :
    ∃ u v:K,∃ nz:u≠0,k ≤ (half∩pull A u v nz).card := by
  by_contra! none
  have cap (u v : K) (nz : u≠0) : load A half (u,v) ≤ (k:ℤ)-1 := by
    rw [load_card _ _ _ _ nz]
    have := none u v nz
    omega
  have nonzero : (2:K)≠0 := by decide
  have capOther (u v : K) (nz : u≠0) : load A other (u,v) ≤ (k:ℤ)-1 := by
    rw [other,load_dilate _ _ _ nonzero]
    exact cap _ _ (mul_ne_zero nz nonzero)
  have h:=two_windows A half other template_facts.2.2.1 ((k:ℤ)-1) ((k:ℤ)-1) cap capOther
  rw [template_facts.1,template_facts.2.1,sz] at h
  norm_num only [ZMod.card,Nat.cast_ofNat] at h
  linarith

theorem quarter_reduction {m k l : ℕ} (sizes : 2*(l-1)<k) (pos : 0<l)
    (gap : (101:ℤ)*100*((k:ℤ)-1)*((k:ℤ)-1)+50*50*(m:ℤ)*((m:ℤ)-1) <
      100*(m:ℤ)*(50*((k:ℤ)-1)+50*((k:ℤ)-1))) (A : Finset K) (sz : A.card=m) (safe : Free A) :
    ∃ B:Finset K,B.card=m ∧ Free B ∧ k ≤ (half∩B).card ∧ l ≤ (quarter∩B).card := by
  obtain ⟨u,v,nz,large⟩:=dense_half gap A sz
  let B:=pull A u v nz
  have bsize : B.card=m := (card_map _).trans sz
  have bsafe : Free B := free_pull A safe u v nz
  change k ≤ (half∩B).card at large
  by_cases first : l ≤ (quarter∩B).card
  · exact ⟨B,bsize,bsafe,large,first⟩
  · have hsum : (half∩B).card ≤ (quarter∩B).card+((dilate 4 quarter)∩B).card := by
      rw [half,union_inter_distrib_right];exact card_union_le _ _
    have nz4 : (4:K)≠0 := by decide
    refine ⟨pull B 4 0 nz4,(card_map _).trans bsize,free_pull B bsafe _ _ _,?_,?_⟩
    · rwa [overlap_dilate,template_facts.2.2.2.2]
    · rw [overlap_dilate];omega

theorem reduce_forty_two (A : Finset K) (sz : A.card=42) (safe : Free A) :
    ∃ B:Finset K,B.card=42 ∧ Free B ∧ 24 ≤ (half∩B).card ∧ 12 ≤ (quarter∩B).card :=
  quarter_reduction (by decide) (by decide) (by decide) A sz safe

theorem reduce_forty (A : Finset K) (sz : A.card=40) (safe : Free A) :
    ∃ B:Finset K,B.card=40 ∧ Free B ∧ 23 ≤ (half∩B).card ∧ 12 ≤ (quarter∩B).card :=
  quarter_reduction (by decide) (by decide) (by decide) A sz safe

#print axioms reduce_forty
end Erdos142DenseHalves
