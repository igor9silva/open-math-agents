import GeometriaDasQuartasPotencias
import PalavraCanonicaDoQuarto

/-! Each affine orbit has a unique representative: maximize square occupancy,
then quartic occupancy, then minimize the quartic word and the full field word.
The resulting occupancy bounds apply to every affine image of the same set. -/
namespace Erdos142AffineNormal
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142ParallelColors (unionWords union_bit)
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def orbitOf (A : Finset G) : Finset (Finset G) :=
  (((univ : Finset G).erase 0) ×ˢ (univ : Finset G)).image (fun p : G × G => moved A p.1 p.2)

theorem in_orbit {A B : Finset G} : B∈orbitOf A ↔ ∃ u v : G,u≠0 ∧ moved A u v=B := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hp,eq⟩:=mem_image.mp h
    exact ⟨u,v,(mem_erase.mp (mem_product.mp hp).1).1,eq⟩
  · rintro ⟨u,v,nz,rfl⟩
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,mem_univ _⟩,rfl⟩

theorem orbit_self (A : Finset G) : A∈orbitOf A :=
  in_orbit.mpr ⟨1,0,one_ne_zero,moved_at_identity A⟩

theorem orbit_trans {A B C : Finset G} (ab : B∈orbitOf A) (bc : C∈orbitOf B) : C∈orbitOf A := by
  obtain ⟨u,v,nu,rfl⟩:=in_orbit.mp ab
  obtain ⟨s,t,ns,rfl⟩:=in_orbit.mp bc
  exact in_orbit.mpr ⟨s*u,s*v+t,mul_ne_zero ns nu,(moved_comp A u v s t).symm⟩

theorem orbit_symm {A B : Finset G} (ab : B∈orbitOf A) : A∈orbitOf B := by
  obtain ⟨u,v,nu,rfl⟩:=in_orbit.mp ab
  refine in_orbit.mpr ⟨u⁻¹,-(u⁻¹*v),inv_ne_zero nu,?_⟩
  rw [moved_comp,inv_mul_cancel₀ nu,add_neg_cancel,moved_at_identity]

theorem orbit_eq {A B : Finset G} (ab : B∈orbitOf A) : orbitOf B=orbitOf A := by
  ext C
  exact ⟨orbit_trans ab,orbit_trans (orbit_symm ab)⟩

theorem pull_in_orbit (A : Finset G) (u v : G) (nz : u≠0) : pull A u v nz∈orbitOf A :=
  orbit_symm (in_orbit.mpr ⟨u,v,nz,moved_from_pull A u v nz⟩)

def fullWord (A : Finset G) : ℕ :=
  unionWords (fun i : ℕ => 2^i) ((List.range 101).filter (fun i => (i:G)∈A))

theorem full_bit (A : Finset G) (i : ℕ) : (fullWord A).testBit i=true ↔ i<101 ∧ (i:G)∈A := by
  simp [fullWord,union_bit,Nat.testBit_two_pow]

theorem full_inj : Function.Injective fullWord := by
  intro A B eq
  ext x
  have bit : (fullWord A).testBit x.val=(fullWord B).testBit x.val := congrArg (fun w : ℕ => w.testBit x.val) eq
  have mem := (full_bit A x.val).symm.trans ((Bool.eq_iff_iff.mp bit).trans (full_bit B x.val))
  simpa [ZMod.val_lt x] using mem

def qCount (A : Finset G) := (half∩A).card
def hCount (A : Finset G) := (quarter∩A).card
def score (A : Finset G) := 26*qCount A+hCount A

private theorem hBound (A : Finset G) : hCount A≤25 := by
  have upper := card_le_card (inter_subset_left (s₁:=quarter) (s₂:=A))
  have exactCount : quarter.card=25 := by decide +kernel
  exact upper.trans_eq exactCount

def Canonical (B : Finset G) : Prop := ∀ C∈orbitOf B,
  score C ≤ score B ∧ (score C=score B → quarterWord B≤quarterWord C) ∧
  (score C=score B → quarterWord C=quarterWord B → fullWord B≤fullWord C)

theorem unique_normal (A : Finset G) : ∃! B : Finset G,B∈orbitOf A ∧ Canonical B := by
  classical
  let O:=orbitOf A
  obtain ⟨T,ht,maxT⟩:=exists_max_image O score ⟨A,orbit_self A⟩
  let V:=O.filter (fun C => score C=score T)
  obtain ⟨U,hu,minU⟩:=exists_min_image V quarterWord ⟨T,mem_filter.mpr ⟨ht,rfl⟩⟩
  let W:=V.filter (fun C => quarterWord C=quarterWord U)
  obtain ⟨B,hb,minB⟩:=exists_min_image W fullWord ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨bv,bw⟩:=mem_filter.mp hb
  obtain ⟨bo,bs⟩:=mem_filter.mp bv
  have normal : Canonical B := by
    intro C hc
    rw [orbit_eq bo] at hc
    refine ⟨by simpa only [bs] using maxT C hc,?_,?_⟩
    · intro eq
      rw [bw]
      exact minU C (mem_filter.mpr ⟨hc,eq.trans bs⟩)
    · intro eq eqw
      exact minB C (mem_filter.mpr ⟨mem_filter.mpr ⟨hc,eq.trans bs⟩,eqw.trans bw⟩)
  refine ⟨B,⟨bo,normal⟩,?_⟩
  rintro C ⟨co,cn⟩
  have bc:=normal C (orbit_trans (orbit_symm bo) co)
  have cb:=cn B (orbit_trans (orbit_symm co) bo)
  have es:=le_antisymm bc.1 cb.1
  have ew:=le_antisymm (cb.2.1 es.symm) (bc.2.1 es)
  exact full_inj (le_antisymm (cb.2.2 es.symm ew.symm) (bc.2.2 es ew))

theorem best_counts {B C : Finset G} (best : Canonical B) (hc : C∈orbitOf B) :
    qCount C≤qCount B ∧ (qCount C=qCount B → hCount C≤hCount B) := by
  have quality := (best C hc).1
  have bound:=hBound B
  unfold score at quality
  constructor <;> omega

theorem denser_quarter {B : Finset G} (best : Canonical B) : qCount B≤2*hCount B := by
  have nz : (4:G)≠0 := by decide
  let C:=pull B 4 0 nz
  have same : qCount C=qCount B := by
    simp only [C,qCount,overlap_dilate,template_facts.2.2.2.2]
  have other := (best_counts best (pull_in_orbit B 4 0 nz)).2 same
  unfold hCount at other
  rw [overlap_dilate] at other
  have sum : (half∩B).card≤(quarter∩B).card+((dilate 4 quarter)∩B).card := by
    rw [half,union_inter_distrib_right];exact card_union_le _ _
  unfold qCount hCount
  omega

theorem size31_counts {B : Finset G} (best : Canonical B) (sz : B.card=31) :
    18≤qCount B ∧ 9≤hCount B := by
  obtain ⟨u,v,nz,lower⟩:=dense_half (m:=31) (k:=18) (by decide) B sz
  have high: 18≤qCount B:=lower.trans (best_counts best (pull_in_orbit B u v nz)).1
  have denser:=denser_quarter best
  exact ⟨high,by omega⟩

theorem size32_counts {B : Finset G} (best : Canonical B) (sz : B.card=32) :
    19≤qCount B ∧ 10≤hCount B := by
  obtain ⟨u,v,nz,lower⟩:=dense_half (m:=32) (k:=19) (by decide) B sz
  have high: 19≤qCount B:=lower.trans (best_counts best (pull_in_orbit B u v nz)).1
  have denser:=denser_quarter best
  exact ⟨high,by omega⟩

#print axioms unique_normal
#print axioms denser_quarter
#print axioms size31_counts
#print axioms size32_counts
end Erdos142AffineNormal
