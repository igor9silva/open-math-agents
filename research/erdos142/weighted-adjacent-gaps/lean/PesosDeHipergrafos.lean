import Mathlib

/-! Finite hypergraphs and weighted links for the proof of Theorem A of
Marcelo Campos and Wojciech Samotij, "Towards an optimal hypergraph
container lemma", Section 3. https://arxiv.org/html/2408.06617v2#S3 -/
namespace CamposSamotij
open Finset
open scoped BigOperators
set_option maxHeartbeats 1200000

abbrev Edge := Finset ℕ
abbrev Graph := Finset Edge

def On (V : Edge) (H : Graph) := ∀ E ∈ H, E ⊆ V
def Uniform (s : ℕ) (H : Graph) := ∀ E ∈ H, E.card = s
def Sperner (H : Graph) := ∀ E ∈ H, ∀ F ∈ H, E ⊆ F → E = F
def Independent (H : Graph) (I : Edge) := ∀ E ∈ H, ¬ E ⊆ I
def HasEdge (H : Graph) (A : Edge) := ∃ E ∈ H, E ⊆ A

noncomputable def weight (p : ℝ) (H : Graph) : ℝ := ∑ E ∈ H, p^E.card
def layer (H : Graph) (s : ℕ) : Graph := H.filter (fun E => E.card = s)
def low (H : Graph) (r : ℕ) : Graph := H.filter (fun E => E.card < r)
def star (H : Graph) (s : ℕ) (L : Edge) : Graph := (layer H s).filter (L ⊆ ·)
def links (H : Graph) (s : ℕ) (L : Edge) : Graph := (star H s L).image (fun E => E \ L)
noncomputable def score (p : ℝ) (H : Graph) (s : ℕ) (L : Edge) : ℝ :=
  ((star H s L).card:ℝ)*p^(s-L.card)

@[simp] theorem mem_layer {E : Edge} {H : Graph} {s : ℕ} :
    E ∈ layer H s ↔ E ∈ H ∧ E.card=s := mem_filter

@[simp] theorem mem_low {E : Edge} {H : Graph} {r : ℕ} :
    E ∈ low H r ↔ E ∈ H ∧ E.card<r := mem_filter

@[simp] theorem mem_star {E L : Edge} {H : Graph} {s : ℕ} :
    E ∈ star H s L ↔ E ∈ H ∧ E.card=s ∧ L⊆E := by
  simp only [star,mem_filter,mem_layer,and_assoc]

theorem uniform_sperner {H : Graph} {s : ℕ} (h : Uniform s H) : Sperner H := by
  intro E he F hf sub
  exact eq_of_subset_of_card_le sub (by rw [h E he,h F hf])

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (H : Graph) : 0 ≤ weight p H :=
  sum_nonneg (fun _ _ => pow_nonneg hp _)

theorem weight_mono {p : ℝ} (hp : 0 ≤ p) {G H : Graph} (sub : G ⊆ H) :
    weight p G ≤ weight p H := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg hp _)

theorem weight_uniform (p : ℝ) {H : Graph} {s : ℕ} (h : Uniform s H) :
    weight p H = (H.card:ℝ)*p^s := by
  unfold weight
  calc
    _ = ∑ _ ∈ H, p^s := sum_congr rfl (fun E he => by rw [h E he])
    _ = _ := by simp

theorem uniform_links (H : Graph) (s : ℕ) (L : Edge) : Uniform (s-L.card) (links H s L) := by
  intro Y hY
  obtain ⟨E,he,rfl⟩ := mem_image.mp hY
  obtain ⟨_,size,inc⟩ := mem_star.mp he
  rw [card_sdiff_of_subset inc,size]

theorem card_links (H : Graph) (s : ℕ) (L : Edge) :
    (links H s L).card=(star H s L).card := by
  apply card_image_of_injOn
  intro E he F hf eqn
  have hE := (mem_star.mp he).2.2
  have hF := (mem_star.mp hf).2.2
  simpa only [sdiff_union_of_subset hE,sdiff_union_of_subset hF] using
    congrArg (fun X : Edge => X∪L) eqn

theorem weight_links (p : ℝ) (H : Graph) (s : ℕ) (L : Edge) :
    weight p (links H s L)=score p H s L := by
  rw [weight_uniform p (uniform_links H s L),card_links,score]

theorem weight_star (p : ℝ) (H : Graph) (s : ℕ) (L : Edge) (h : L.card ≤ s) :
    weight p (star H s L)=score p H s L*p^L.card := by
  rw [weight_uniform p (fun E he => (mem_star.mp he).2.1),score,mul_assoc,←pow_add,
      Nat.sub_add_cancel h]

theorem star_mono {G H : Graph} (sub : G ⊆ H) (s : ℕ) (L : Edge) :
    star G s L ⊆ star H s L := by
  intro E he
  obtain ⟨hE,rest⟩ := mem_star.mp he
  exact mem_star.mpr ⟨sub hE,rest⟩

theorem score_mono {p : ℝ} (hp : 0 ≤ p) {G H : Graph} (sub : G ⊆ H) (s : ℕ) (L : Edge) :
    score p G s L ≤ score p H s L :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (star_mono sub s L)) (pow_nonneg hp _)

theorem score_union_le {p : ℝ} (hp : 0 ≤ p) (G H : Graph) (s : ℕ) (L : Edge) :
    score p (G∪H) s L ≤ score p G s L + score p H s L := by
  have id : star (G∪H) s L = star G s L ∪ star H s L := by
    ext E
    simp only [mem_star,mem_union]
    tauto
  unfold score
  rw [id,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  exact_mod_cast card_union_le (star G s L) (star H s L)

theorem star_links_subset (H : Graph) (s : ℕ) (L X : Edge) :
    star (links H s L) (s-L.card) X ⊆ (star H s (X∪L)).image (fun E => E \ L) := by
  intro Y hy
  obtain ⟨mem,_,inc⟩ := mem_star.mp hy
  obtain ⟨E,he,rfl⟩ := mem_image.mp mem
  obtain ⟨inH,sz,sub⟩ := mem_star.mp he
  exact mem_image.mpr ⟨E,mem_star.mpr ⟨inH,sz,union_subset (inc.trans sdiff_subset) sub⟩,rfl⟩

theorem links_disjoint {H : Graph} {s : ℕ} {L Y : Edge} (hy : Y ∈ links H s L) :
    Disjoint Y L := by
  obtain ⟨E,_,rfl⟩ := mem_image.mp hy
  exact disjoint_sdiff_self_left

theorem score_links_le {p : ℝ} (hp : 0 ≤ p) (H : Graph) (s : ℕ) {L X : Edge}
    (disj : Disjoint X L) :
    score p (links H s L) (s-L.card) X ≤ score p H s (X∪L) := by
  have cnt := (card_le_card (star_links_subset H s L X)).trans card_image_le
  unfold score
  rw [card_union_of_disjoint disj,show s-L.card-X.card=s-(X.card+L.card) by omega]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (pow_nonneg hp _)

theorem score_zero_of_empty (p : ℝ) {H : Graph} {s : ℕ} {X : Edge}
    (he : star H s X = ∅) : score p H s X = 0 := by simp [score,he]

#print axioms weight_links
#print axioms score_links_le
end CamposSamotij
