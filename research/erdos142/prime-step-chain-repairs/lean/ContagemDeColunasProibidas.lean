import JanelasComColunasProibidas

/-! Count all transversals of minimum tile cardinality with forbidden residues.
The ordered palette of eligible columns identifies the layouts with multisets. -/
namespace Erdos142WindowTiling
open Finset Erdos142ChainRepair
set_option maxHeartbeats 1200000

abbrev Families (p q t : ℕ) (F : Finset ℕ) :=
  { H : Finset ℕ // Hits p (q*p+t) H ∧ H.card=q ∧ ∀ y∈H,y%p∉F }

private def palette (p t : ℕ) (F : Finset ℕ) :
    Fin (eligible p t F).card ≃o ↥(eligible p t F) := (eligible p t F).orderIsoOfFin rfl

private def liftOffsets {p q t : ℕ} {F : Finset ℕ} (f : Down q (eligible p t F).card) (i : Fin q) : ℕ :=
  (palette p t F (f.val i)).val

private def toFamily {p q t : ℕ} (tp : t<p) (F : Finset ℕ) (f : Down q (eligible p t F).card) :
    Families p q t F :=
  ⟨layout p q (liftOffsets f), (classify tp _ _).mpr
    ⟨liftOffsets f,fun _ _ ij => (palette p t F).monotone (f.property ij),
     fun i => (palette p t F (f.val i)).property,rfl⟩⟩

private theorem families_bijection {p q t : ℕ} (tp : t<p) (F : Finset ℕ) :
    Function.Bijective (toFamily (q:=q) tp F) := by
  constructor
  · intro f g eq
    have bounded (h : Down q (eligible p t F).card) (i : Fin q) : liftOffsets h i < p :=
      (mem_Ico.mp (mem_sdiff.mp (palette p t F (h.val i)).property).1).2
    have same:=layout_unique (bounded f) (bounded g) (congrArg Subtype.val eq)
    apply Subtype.ext
    funext i
    apply (palette p t F).injective
    exact Subtype.ext (congrFun same i)
  · rintro ⟨H,hit⟩
    obtain ⟨u,anti,legal,rfl⟩ := (classify tp F H).mp hit
    let v (i : Fin q) : ↥(eligible p t F) := ⟨u i,legal i⟩
    let f (i : Fin q) := (palette p t F).symm (v i)
    have weak : Antitone f := fun _ _ hij => (palette p t F).symm.monotone (anti hij)
    refine ⟨⟨f,weak⟩,Subtype.ext ?_⟩
    change layout p q (liftOffsets ⟨f,weak⟩)=layout p q u
    congr 1
    funext i
    simp [liftOffsets,f,v]

/-- For any forbidden palette, including the empty and full palettes, the
number of distinct cardinality-q transversals of all windows in [0,qp+t). -/
theorem count_families {p q t : ℕ} (tp : t<p) (F : Finset ℕ) :
    Nat.card (Families p q t F)=((eligible p t F).card+q-1).choose q := by
  rw [←Nat.card_congr (Equiv.ofBijective _ (families_bijection (q:=q) tp F)),count_down]

#print axioms count_families
end Erdos142WindowTiling
