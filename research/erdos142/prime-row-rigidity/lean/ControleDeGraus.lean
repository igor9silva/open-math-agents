import ConsultasDeHipergrafos

/-! Preservation of the weighted codegree bounds in Campos--Samotij,
Theorem A, Section 3.3. -/
namespace CamposSamotij
open Finset
set_option maxHeartbeats 1800000

def Controlled (V : Edge) (r : ℕ) (p b : ℝ) (H : Graph) : Prop :=
  ∀ t X, X ⊆ V → 0 < X.card → X.card<t → t<r → score p H t X ≤ 2*b

theorem off_layer (p : ℝ) {F : Graph} {u t : ℕ} (unif : Uniform u F) (ne : t≠u) (X : Edge) :
    score p F t X = 0 := by
  apply score_zero_of_empty
  apply eq_empty_iff_forall_notMem.mpr
  intro E he
  obtain ⟨hE,size,_⟩ := mem_star.mp he
  exact ne (size.symm.trans (unif E hE))

theorem uniform_controlled {V : Edge} {r : ℕ} {p b : ℝ} {H : Graph}
    (hb : 0 ≤ b) (uni : Uniform r H) : Controlled V r p b H := by
  intro t X _ _ _ tr
  rw [off_layer p uni (Nat.ne_of_lt tr)]
  positivity

theorem update_controlled {V : Edge} {r s u : ℕ} {p b : ℝ} {H F : Graph} {L : Edge}
    (hp : 0 ≤ p) (prev : Controlled V r p b H) (pivot : Pivot V r p b H s L)
    (uni : Uniform u F) (us : u<s)
    (added : ∀ X ⊆ V, 0 < X.card → X.card<u → score p F u X ≤ b) :
    Controlled V r p b (update H F) := by
  intro t X sub xp xt tr
  have inc : update H F ⊆ H∪F := by
    intro E he
    rcases mem_update.mp he with old|new
    · exact mem_union_left _ old.1
    · exact mem_union_right _ new
  have le := (score_mono hp inc t X).trans (score_union_le hp H F t X)
  by_cases eqn : t=u
  · subst t
    have a := (pivot.earlier sub xp xt us).le
    have y := added X sub xp xt
    linarith
  · rw [off_layer p uni eqn,add_zero] at le
    exact le.trans (prev t X sub xp xt tr)

theorem rejected_controlled {V : Edge} {r s : ℕ} {p b : ℝ} {H : Graph} {L : Edge}
    (hp : 0 ≤ p) (p₁ : p ≤ 1) (pb : p ≤ b) (prev : Controlled V r p b H)
    (pivot : Pivot V r p b H s L) : Controlled V r p b (update H {L}) := by
  apply update_controlled hp prev pivot (u:=L.card)
    (fun E he => by rw [mem_singleton.mp he]) pivot.short
  intro X _ _ xl
  have sub : star {L} L.card X ⊆ ({L}:Graph) := fun _ he => (mem_star.mp he).1
  have cnt : ((star {L} L.card X).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (star {L} L.card X).card ≤ 1 by simpa using card_le_card sub)
  calc
    score p {L} L.card X ≤ 1*p^(L.card-X.card) :=
      mul_le_mul_of_nonneg_right cnt (pow_nonneg hp _)
    _ = p^(L.card-X.card) := one_mul _
    _ ≤ p^1 := pow_le_pow_of_le_one hp p₁ (by omega)
    _ ≤ b := by simpa using pb

theorem accepted_controlled {V : Edge} {r s : ℕ} {p b : ℝ} {H : Graph} {L : Edge}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (prev : Controlled V r p b H)
    (pivot : Pivot V r p b H s L) :
    Controlled V r p b (update H (links H s L)) := by
  have lp := pivot.pos
  have ls := pivot.short
  apply update_controlled hp prev pivot (uniform_links H s L) (by omega)
  intro X sub xp xu
  by_cases disj : Disjoint X L
  · apply (score_links_le hp H s disj).trans
    apply le_of_lt (pivot.larger (union_subset sub pivot.inside) ?_ ?_)
    · rw [card_union_of_disjoint disj]; omega
    · rw [card_union_of_disjoint disj]; omega
  · rw [score_zero_of_empty p (show star (links H s L) (s-L.card) X=∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro Y hy
      obtain ⟨hY,_,inc⟩ := mem_star.mp hy
      exact disj ((links_disjoint hY).mono_left inc))]
    exact hb

#print axioms accepted_controlled
#print axioms rejected_controlled
end CamposSamotij
