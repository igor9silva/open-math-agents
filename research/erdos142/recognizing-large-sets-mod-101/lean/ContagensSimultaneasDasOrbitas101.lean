import RepresentanteAfimDeMaiorIntersecao
import GeometriaParalela101
import ExemplosEmPalavras101

/-! A column of 101 bits describes all translations. Adding columns in a
balanced tree counts a template's intersections at all translations at once. -/
namespace Erdos142AffineNormal
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SquareExamples Erdos142Packed
open Erdos142BitSliced (place addPlanes add_exact)
open Erdos142ParallelColors (unionWords)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

inductive SiteTree where
  | site (x : G)
  | join (left right : SiteTree)

def SiteTree.points : SiteTree → List G
  | .site x => [x]
  | .join a b => a.points++b.points

def SiteTree.counts (w : ℕ) (u : G) : SiteTree → List ℕ
  | .site x => [spin 1 w (u*x)]
  | .join a b => addPlanes (a.counts w u) (b.counts w u) 0

theorem count_translation (T : SiteTree) (w : ℕ) (u v : G) :
    place (T.counts w u) v.val=T.points.countP (fun x => w.testBit (u*x+v).val) := by
  induction T with
  | site x =>
    have h : (spin 1 w (u*x)).testBit v.val=w.testBit (u*x+v).val := by
      simpa only [readAt,sample,position,Nat.mul_zero,Nat.zero_add,add_comm v] using
        spin_at 1 w 0 v (u*x) (by decide)
    simp [SiteTree.counts,SiteTree.points,place,h,Bool.toNat]
  | join a b ha hb =>
    simp [SiteTree.counts,SiteTree.points,add_exact,ha,hb,List.countP_append]

theorem template_count {T : SiteTree} {S : Finset G} (template : T.points.toFinset=S)
    (distinct : T.points.Nodup) (w : ℕ) (u v : G) (nz : u≠0) :
    place (T.counts w u) v.val=(S∩pull (decoded w) u v nz).card := by
  let P (x : G) := w.testBit (u*x+v).val=true
  have sets : T.points.toFinset.filter P=S∩pull (decoded w) u v nz := by
    ext x
    simp [P,template,mem_pull,decoded]
  rw [←sets,distinct.card_eq_countP,count_translation]
  simp [P]

def sourceQuarter (w : ℕ) (u v : G) := unionWords (fun i : ℕ => 2^i)
  ((List.range 25).filter (fun i => w.testBit (u*point i+v).val))

def sourceField (w : ℕ) (u v : G) := unionWords (fun i : ℕ => 2^i)
  ((List.range 101).filter (fun i => w.testBit (u*(i:G)+v).val))

theorem source_quarter (w : ℕ) (u v : G) (nz : u≠0) :
    sourceQuarter w u v=quarterWord (pull (decoded w) u v nz) := by
  simp [sourceQuarter,quarterWord,mem_pull,decoded]

theorem source_field (w : ℕ) (u v : G) (nz : u≠0) :
    sourceField w u v=fullWord (pull (decoded w) u v nz) := by
  simp [sourceField,fullWord,mem_pull,decoded]

structure TranslationRow where
  slope : G
  squares : List ℕ
  quartics : List ℕ

def TranslationRow.valid (r : TranslationRow) (Q H : SiteTree) (w z label : ℕ) : Prop :=
  Q.counts w r.slope=r.squares ∧ H.counts w r.slope=r.quartics ∧ ∀ v : G,
    let value:=26*place r.squares v.val+place r.quartics v.val
    value≤z ∧ (value=z → label≤ sourceQuarter w r.slope v) ∧
    (value=z → sourceQuarter w r.slope v=label → w≤ sourceField w r.slope v)

instance (r : TranslationRow) (Q H : SiteTree) (w z label : ℕ) : Decidable (r.valid Q H w z label) := by
  unfold TranslationRow.valid;infer_instance

theorem canonical_of_rows (Q H : SiteTree) {w z label : ℕ}
    (qs : Q.points.toFinset=half) (qn : Q.points.Nodup)
    (hs : H.points.toFinset=quarter) (hn : H.points.Nodup)
    (self : score (decoded w)=z ∧ quarterWord (decoded w)=label ∧ fullWord (decoded w)=w)
    (rows : List TranslationRow)
    (cover : ∀ u : G,u≠0 → ∃ r∈rows,r.slope=u)
    (checks : ∀ r∈rows,r.valid Q H w z label) : Canonical (decoded w) := by
  intro C hc
  obtain ⟨s,t,ns,rfl⟩:=in_orbit.mp hc
  rw [moved_as_pull _ _ _ ns]
  let u:=s⁻¹
  let v:= -(s⁻¹*t)
  have nz : u≠0:=inv_ne_zero ns
  obtain ⟨r,hr,slope⟩:=cover u nz
  obtain ⟨sq,hq,comparison⟩:=checks r hr
  have qs' : place r.squares v.val=qCount (pull (decoded w) u v nz) := by
    rw [←sq,slope];exact template_count qs qn w u v nz
  have hs' : place r.quartics v.val=hCount (pull (decoded w) u v nz) := by
    rw [←hq,slope];exact template_count hs hn w u v nz
  have h:=comparison v
  dsimp only at h
  rw [qs',hs',←score,slope,source_quarter _ _ _ nz,source_field _ _ _ nz] at h
  simpa only [self.1,self.2.1,self.2.2] using h

#print axioms count_translation
#print axioms canonical_of_rows
end Erdos142AffineNormal
