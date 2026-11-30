import AtualizacaoDeHipergrafos

/-! Choosing the first heavy layer and a largest heavy link, as in
Campos--Samotij, Theorem A. Both choices depend only on the current graph. -/
namespace CamposSamotij
open Finset
set_option maxHeartbeats 1200000

structure Heavy (V : Edge) (r : ℕ) (p b : ℝ) (H : Graph) (s : ℕ) (L : Edge) : Prop where
  inside : L ⊆ V
  pos : 0 < L.card
  short : L.card < s
  bounded : s ≤ r
  heavy : b ≤ score p H s L

structure Pivot (V : Edge) (r : ℕ) (p b : ℝ) (H : Graph) (s : ℕ) (L : Edge) : Prop
    extends Heavy V r p b H s L where
  least : ∀ t X, Heavy V r p b H t X → s ≤ t
  largest : ∀ X, Heavy V r p b H s X → X.card ≤ L.card

theorem choose_pivot {V : Edge} {r : ℕ} {p b : ℝ} {H : Graph}
    (existsHeavy : ∃ s L, Heavy V r p b H s L) :
    ∃ s L, Pivot V r p b H s L := by
  classical
  let s := Nat.find existsHeavy
  obtain ⟨A,hA⟩ := Nat.find_spec existsHeavy
  let candidates := V.powerset.filter (Heavy V r p b H s)
  have has : A ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr hA.inside,hA⟩
  obtain ⟨L,hL,maxL⟩ := exists_max_image candidates card ⟨A,has⟩
  refine ⟨s,L,⟨(mem_filter.mp hL).2,?_,?_⟩⟩
  · intro t X h
    exact Nat.find_min' existsHeavy ⟨X,h⟩
  · intro X hx
    exact maxL X (mem_filter.mpr ⟨mem_powerset.mpr hx.inside,hx⟩)

theorem Pivot.earlier {V : Edge} {r s t : ℕ} {p b : ℝ} {H : Graph} {L X : Edge}
    (pivot : Pivot V r p b H s L) (sub : X ⊆ V) (xp : 0 < X.card)
    (xs : X.card<t) (ts : t<s) : score p H t X < b := by
  by_contra! h
  have ord := pivot.least t X ⟨sub,xp,xs,(Nat.le_of_lt ts).trans pivot.bounded,h⟩
  omega

theorem Pivot.larger {V : Edge} {r s : ℕ} {p b : ℝ} {H : Graph} {L X : Edge}
    (pivot : Pivot V r p b H s L) (sub : X ⊆ V) (lx : L.card<X.card)
    (xs : X.card<s) : score p H s X < b := by
  by_contra! h
  have ord := pivot.largest X ⟨sub,by omega,xs,pivot.bounded,h⟩
  omega

theorem Heavy.has_star {V : Edge} {r s : ℕ} {p b : ℝ} {H : Graph} {L : Edge}
    (query : Heavy V r p b H s L) (bp : 0 < b) : (star H s L).Nonempty := by
  by_contra! he
  have h := query.heavy
  rw [score_zero_of_empty p he] at h
  linarith

theorem Heavy.replace_rejected {V : Edge} {r s : ℕ} {p b : ℝ} {H : Graph} {L : Edge}
    (query : Heavy V r p b H s L) (bp : 0 < b) : Replacement H {L} L.card := by
  obtain ⟨E,he⟩ := query.has_star bp
  obtain ⟨hE,sz,sub⟩ := mem_star.mp he
  refine ⟨singleton_nonempty L,?_,?_⟩
  · intro Y hY
    rw [mem_singleton.mp hY]
  · intro Y hY
    rw [mem_singleton.mp hY]
    exact ⟨E,hE,sub,sz ▸ query.short⟩

theorem Heavy.replace_accepted {V : Edge} {r s : ℕ} {p b : ℝ} {H : Graph} {L : Edge}
    (query : Heavy V r p b H s L) (bp : 0 < b) : Replacement H (links H s L) (s-L.card) := by
  obtain ⟨E,he⟩ := query.has_star bp
  refine ⟨⟨E \ L,mem_image.mpr ⟨E,he,rfl⟩⟩,uniform_links H s L,?_⟩
  intro Y hY
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hY
  obtain ⟨ha,sz,sub⟩ := mem_star.mp hA
  refine ⟨A,ha,sdiff_subset,?_⟩
  rw [card_sdiff_of_subset sub,sz]
  have := query.pos
  have := query.short
  omega

#print axioms choose_pivot
#print axioms Heavy.replace_accepted
end CamposSamotij
