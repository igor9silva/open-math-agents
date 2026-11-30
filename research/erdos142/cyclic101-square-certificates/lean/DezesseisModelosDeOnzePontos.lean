import OnzePistasParaAsDezesseisClasses

/-! Each of the 16 explicit eleven-point templates determines a single large
four-progression-free set. Their affine images form a perfect matching with
the 161,600 known labelled solutions under containment. -/
namespace Erdos142ElevenTemplates
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits
open Erdos142DenseHalves Erdos142QuarterAtlas

set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

def seed (i : Fin 16) : Finset G :=
  ([OnzePositivosK0.core,
    OnzePositivosK1.core,
    OnzePositivosK2.core,
    OnzePositivosK3.core,
    OnzePositivosK4.core,
    OnzePositivosK5.core,
    OnzePositivosK6.core,
    OnzePositivosK7.core,
    OnzePositivosK8.core,
    OnzePositivosK9.core,
    OnzePositivosK10.core,
    OnzePositivosK11.core,
    OnzePositivosK12.core,
    OnzePositivosK13.core,
    OnzePositivosK14.core,
    OnzePositivosK15.core] : List (Finset G)).getD i.val ∅

private theorem seed_facts : ∀ i : Fin 16, (seed i).card = 11 ∧ seed i ⊆ representative i := by
  decide +kernel

private theorem identifies (i : Fin 16) (A : Finset G) (safe : Free A)
    (large : 31 ≤ A.card) (inside : seed i ⊆ A) : A = representative i := by
  fin_cases i
  · exact (OnzePositivosK0.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK1.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK2.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK3.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK4.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK5.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK6.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK7.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK8.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK9.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK10.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK11.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK12.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK13.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK14.unique A safe inside large).trans (by decide +kernel)
  · exact (OnzePositivosK15.unique A safe inside large).trans (by decide +kernel)

abbrev Placement := Fin 16 × (G × G)

def positions : Finset Placement :=
  (univ : Finset (Fin 16)) ×ˢ (((univ : Finset G).erase 0) ×ˢ (univ : Finset G))

private theorem legal (p : Placement) : p ∈ positions ↔ p.2.1 ≠ 0 := by
  simp [positions]

def template (p : Placement) : Finset G := moved (seed p.1) p.2.1 p.2.2
def completion (p : Placement) : Finset G := moved (representative p.1) p.2.1 p.2.2
def templates : Finset (Finset G) := positions.image template
def containedTemplates (A : Finset G) : Finset (Finset G) := templates.filter (· ⊆ A)

private theorem inside_completion (p : Placement) : template p ⊆ completion p :=
  image_subset_image (seed_facts p.1).2

private theorem completion_size {p : Placement} (hp : p ∈ positions) : (completion p).card = 31 :=
  (moved_size _ p.2.1 p.2.2 ((legal p).mp hp)).trans (size p.1)

private theorem completion_free {p : Placement} (hp : p ∈ positions) : Free (completion p) :=
  moved_free (free p.1) p.2.1 p.2.2 ((legal p).mp hp)

theorem decoded_by_containment {p : Placement} (hp : p ∈ positions) {A : Finset G}
    (safe : Free A) (large : 31 ≤ A.card) (inside : template p ⊆ A) : A = completion p := by
  have nz := (legal p).mp hp
  let B := pull A p.2.1 p.2.2 nz
  have back : seed p.1 ⊆ B := by
    intro x hx
    exact (mem_pull _ _ _ _ _).mpr (inside (mem_image.mpr ⟨x, hx, rfl⟩))
  have cardB : B.card = A.card := card_map _
  have eq := identifies p.1 B (free_pull A safe p.2.1 p.2.2 nz) (cardB.symm ▸ large) back
  exact (moved_from_pull A p.2.1 p.2.2 nz).symm.trans (congrArg (fun S => moved S p.2.1 p.2.2) eq)

private theorem same_completion {p q : Placement} (hp : p ∈ positions) (hq : q ∈ positions)
    (eq : completion p = completion q) : p = q := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  have ha := (legal _).mp hp
  have hb := (legal _).mp hq
  obtain rfl := independent ha hb eq
  exact Prod.ext rfl (same_map (size i) (free i) a b ha hb eq)

theorem template_injective : Set.InjOn template positions := by
  intro p hp q hq eq
  have inside : template q ⊆ completion p := eq ▸ inside_completion p
  exact same_completion hp hq (decoded_by_containment hq (completion_free hp) (completion_size hp).ge inside)

theorem template_count : templates.card = 161600 := by
  rw [templates, card_image_of_injOn template_injective]
  simp [positions, card_erase_of_mem, ZMod.card]

theorem all_have_eleven {S : Finset G} (hs : S ∈ templates) : S.card = 11 := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
  exact (moved_size _ p.2.1 p.2.2 ((legal p).mp hp)).trans (seed_facts p.1).1

theorem matches_completion {p : Placement} (hp : p ∈ positions) :
    containedTemplates (completion p) = {template p} := by
  ext S
  simp only [containedTemplates, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hs, inside⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    have eq := decoded_by_containment hq (completion_free hp) (completion_size hp).ge inside
    exact congrArg template (same_completion hp hq eq).symm
  · rintro rfl
    exact ⟨mem_image.mpr ⟨p, hp, rfl⟩, inside_completion p⟩

theorem known_iff_has_template {A : Finset G} (safe : Free A) (large : 31 ≤ A.card) :
    A ∈ family univ ↔ (containedTemplates A).Nonempty := by
  constructor
  · intro known
    obtain ⟨i, _, u, v, nz, rfl⟩ := mem_family.mp known
    have hp := (legal (i,u,v)).mpr nz
    exact ⟨template (i,u,v), mem_filter.mpr ⟨mem_image.mpr ⟨_, hp, rfl⟩, inside_completion (i,u,v)⟩⟩
  · rintro ⟨S, hs⟩
    obtain ⟨hs, inside⟩ := mem_filter.mp hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    have eq := decoded_by_containment hp safe large inside
    exact mem_family.mpr ⟨p.1, mem_univ _, p.2.1, p.2.2, (legal _).mp hp, eq.symm⟩

theorem match_count {A : Finset G} (safe : Free A) (large : 31 ≤ A.card) :
    (containedTemplates A).card = if A ∈ family univ then 1 else 0 := by
  split_ifs with ha
  · obtain ⟨i, _, u, v, nz, rfl⟩ := mem_family.mp ha
    exact (congrArg Finset.card (matches_completion ((legal (i,u,v)).mpr nz))).trans (card_singleton _)
  · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (ha ∘ (known_iff_has_template safe large).mpr))

theorem every_larger_set_avoids_templates {A : Finset G} (safe : Free A) (large : 32 ≤ A.card) :
    containedTemplates A = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨S, hs⟩
  obtain ⟨hs, inside⟩ := mem_filter.mp hs
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
  have same := decoded_by_containment hp safe (by omega) inside
  have sizeA := (congrArg Finset.card same).trans (completion_size hp)
  omega

#print axioms template_count
#print axioms matches_completion
#print axioms match_count
#print axioms every_larger_set_avoids_templates
end Erdos142ElevenTemplates
