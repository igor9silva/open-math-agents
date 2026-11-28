import Dupla147
import Mathlib.Tactic.IntervalCases

/-!
# Maximal digit palettes containing the 60-point seed
For each positive stride, this determines exactly which supersets of the seed
in [1,147] allow independent four-term-progression-free row fillings.
-/
namespace Erdos142Palettes

open Erdos142Blocks Erdos142Two

private theorem rect289 {D : Set ℤ} (bounded : D ⊆ Set.Icc 1 147)
    (h4 : 4 ∉ D) (h146 : 146 ∉ D) : Rectifies 289 D := by
  intro a ha b hb c hc d hd e f
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := f
  have limits (x : ℤ) (hx : x ∈ D) : 1 ≤ x ∧ x ≤ 147 ∧ x ≠ 4 ∧ x ≠ 146 :=
    ⟨(bounded hx).1,(bounded hx).2,fun h => h4 (h ▸ hx),fun h => h146 (h ▸ hx)⟩
  obtain ⟨_,_,_,_⟩ := limits a ha
  obtain ⟨_,_,_,_⟩ := limits b hb
  obtain ⟨_,_,_,_⟩ := limits c hc
  obtain ⟨_,_,_,_⟩ := limits d hd
  have ul : -1 ≤ u := by omega
  have uu : u ≤ 1 := by omega
  have vl : -1 ≤ v := by omega
  have vu : v ≤ 1 := by omega
  change a+c=2*b ∧ b+d=2*c
  interval_cases u <;> interval_cases v <;> omega

private theorem rect291 {D : Set ℤ} (bounded : D ⊆ Set.Icc 1 147)
    (h146 : 146 ∉ D) : Rectifies 291 D := by
  intro a ha b hb c hc d hd e f
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := f
  have limits (x : ℤ) (hx : x ∈ D) : 1 ≤ x ∧ x ≤ 147 ∧ x ≠ 146 :=
    ⟨(bounded hx).1,(bounded hx).2,fun h => h146 (h ▸ hx)⟩
  obtain ⟨_,_,_⟩ := limits a ha
  obtain ⟨_,_,_⟩ := limits b hb
  obtain ⟨_,_,_⟩ := limits c hc
  obtain ⟨_,_,_⟩ := limits d hd
  have ul : -1 ≤ u := by omega
  have uu : u ≤ 1 := by omega
  have vl : -1 ≤ v := by omega
  have vu : v ≤ 1 := by omega
  change a+c=2*b ∧ b+d=2*c
  interval_cases u <;> interval_cases v <;> omega

private def pair (u v : ℤ) : Set ℤ := {a | a=u ∨ a=v}

private theorem pair_free (u v : ℤ) : Free (pair u v) := by
  intro a ha b hb c hc d hd he
  rcases he with ⟨eq₁,eq₂⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> omega

/-- Two specified digits in each of two consecutive rows witness failure
as soon as the assembled four numbers form a nonconstant progression. -/
private theorem obstruction {q : ℕ} {D : Set ℤ} {a b c d : ℤ}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (quad : Quad a b (q+c) (q+d)) (diff : a ≠ b) : ¬Universal q D := by
  intro universal
  let F := fun i : ℤ => if i=0 then pair a b else pair c d
  have bounded : ∀ i ∈ pair 0 1, F i ⊆ D := by
    intro i _ x hx
    by_cases e : i=0
    · simp only [F,e,if_true] at hx
      rcases hx with rfl|rfl <;> assumption
    · simp only [F,e,if_false] at hx
      rcases hx with rfl|rfl <;> assumption
  have clean : ∀ i ∈ pair 0 1, Free (F i) := by
    intro i _
    dsimp [F]; split <;> apply pair_free
  have all := universal (pair 0 1) (pair_free _ _) F bounded clean
  have in₀ (x : ℤ) (hx : x ∈ pair a b) : x ∈ Stack (q:ℤ) (pair 0 1) F :=
    ⟨0,Or.inl rfl,x,by simpa [F] using hx,by ring⟩
  have in₁ (x : ℤ) (hx : x ∈ pair c d) : (q:ℤ)+x ∈ Stack (q:ℤ) (pair 0 1) F :=
    ⟨1,Or.inr rfl,x,by simpa [F] using hx,by ring⟩
  exact diff (all _ (in₀ _ (Or.inl rfl)) _ (in₀ _ (Or.inr rfl))
    _ (in₁ _ (Or.inl rfl)) _ (in₁ _ (Or.inr rfl)) quad)

private theorem universal_of_rect {q : ℕ} (hq : 0 < q) {D : Set ℤ}
    (rect : Rectifies (q:ℤ) D) : Universal q D := by
  intro A free F hc hf
  exact independent_rows (by exact_mod_cast hq.ne') rect free F hc hf

/-- For every palette between the seed and [1,147], these are exactly the
allowable strides. At 289, admissibility excludes precisely 4 and 146.
At 291, it excludes precisely 146. -/
theorem exact_palettes {q : ℕ} (hq : 0 < q) {D : Set ℤ} (lower : Seed ⊆ D)
    (bounded : D ⊆ Set.Icc 1 147) :
    Universal q D ↔ (q=289 ∧ 4 ∉ D ∧ 146 ∉ D) ∨
      (q=291 ∧ 146 ∉ D) ∨ 293 ≤ q := by
  constructor
  · intro safe
    have seedTest : Free (TwoCopies q) := by
      apply (universal_iff_two_copies hq (Set.Subset.refl Seed) seed_in_palette).1
      intro A hA F hF hf
      exact safe A hA F (fun i hi => Set.Subset.trans (hF i hi) lower) hf
    have s1 : (1:ℤ) ∈ D := lower (by decide +kernel : (1:ℤ) ∈ seedDigits)
    have s2 : (2:ℤ) ∈ D := lower (by decide +kernel : (2:ℤ) ∈ seedDigits)
    have s144 : (144:ℤ) ∈ D := lower (by decide +kernel : (144:ℤ) ∈ seedDigits)
    have s147 : (147:ℤ) ∈ D := lower (by decide +kernel : (147:ℤ) ∈ seedDigits)
    rcases (two_copies_exact hq).1 seedTest with rfl | rfl | large
    · refine Or.inl ⟨rfl,?_,?_⟩
      · intro s4
        exact obstruction s4 s147 s1 s144 (by norm_num [Quad]) (by decide) safe
      · intro s146
        exact obstruction s1 s146 s2 s147 (by norm_num [Quad]) (by decide) safe
    · refine Or.inr (Or.inl ⟨rfl,?_⟩)
      intro s146
      exact obstruction s2 s147 s1 s146 (by norm_num [Quad]) (by decide) safe
    · exact Or.inr (Or.inr large)
  · rintro (⟨rfl,h4,h146⟩ | ⟨rfl,h146⟩ | large)
    · exact universal_of_rect hq (rect289 bounded h4 h146)
    · exact universal_of_rect hq (rect291 bounded h146)
    · exact universal_of_rect hq (interval_rectifies bounded (by omega))

#print axioms exact_palettes
end Erdos142Palettes
