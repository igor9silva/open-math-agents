import MenorJanelaDasTresCopias
import CoberturaDePalavraCiclica

namespace ThreeLayerChoices
open Finset Erdos142CyclicWords
set_option maxRecDepth 500000
set_option maxHeartbeats 0

/-- Membership in a cyclic arc beginning at s, measured in its positive direction. -/
def fits_arc (U : Finset ℕ) (s : Fin 9777) (W : ℕ) :=
  ∀ x∈U, (x+9777-s.val)%9777<W

/-- Even after choosing all 544 pairs and the origin of the window,
6465 positions are necessary and sufficient for this fixed low support. -/
theorem minimum_circular_width (W : ℕ) :
    (∃ U∈family, ∃ s : Fin 9777, fits_arc U s W) ↔ 6465≤W := by
  constructor
  · rintro ⟨U,member,s,fit⟩
    obtain ⟨c,_,rfl⟩ := mem_image.mp member
    let t : Fin 3259 := ⟨s.val%3259,Nat.mod_lt _ (by decide)⟩
    obtain ⟨j,small,marked⟩ := CyclicGap.locates t
    let r : Low := ⟨(t.val+3205+j.val)%3259,mem_filter.mpr ⟨mem_range.mpr small,marked⟩⟩
    have digit : r.val = (s.val%3259+3205+j.val)%3259 := rfl
    have pairs := (c r).property
    obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp (show 1<(c r).val.card by omega)
    have inside (e : Fin 3) (he : e∈(c r).val) :
        (code r e+9777-s.val)%9777<W := by
      apply fit
      apply mem_biUnion.mpr
      exact ⟨r,mem_attach _ _,mem_image.mpr ⟨e,he,rfl⟩⟩
    have left := inside i hi
    have right := inside l hl
    have sr := s.isLt
    have jr := j.isLt
    have ir := i.isLt
    have lr := l.isLt
    dsimp only [code] at left right
    by_contra! short
    apply ne
    apply Fin.ext
    omega
  · intro enough
    obtain ⟨U,member,fit⟩ := (minimum_initial_width 6465).2 le_rfl
    refine ⟨U,member,0,?_⟩
    intro x hx
    have h := mem_range.mp (fit hx)
    change (x+9777-0)%9777<W
    omega

#print axioms minimum_circular_width
end ThreeLayerChoices
