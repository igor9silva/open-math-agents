import ConsultasDeHipergrafos
import PesoDeCoberturas

/-! Deterministic recovery of a container from an accepted fingerprint.
The stability condition permits any intermediate input between a fingerprint
and the original independent set, as in Campos--Samotij, Section 3.3. -/
namespace CamposSamotij
open Finset
set_option maxHeartbeats 1800000

structure Output (V : Edge) (H : Graph) (p K : ℝ) (g c : Edge → Edge) (I : Edge) : Prop where
  fingerprint : g I ⊆ I
  inside : I ⊆ c I
  vertices : c I ⊆ V
  cheap : CoveredCheaply H p (c I)
  small : ((g I).card:ℝ) ≤ K
  stable : ∀ J, g I ⊆ J → J ⊆ I → c J = c I

def Fingerprinted (V : Edge) (H : Graph) (p K : ℝ) : Prop :=
  ∃ g c : Edge → Edge, ∀ I ⊆ V, Independent H I → Output V H p K g c I

theorem leaf {V C : Edge} {H : Graph} {p K : ℝ} (within : C ⊆ V)
    (contains : ∀ I ⊆ V, Independent H I → I ⊆ C)
    (cover : CoveredCheaply H p C) (capacity : 0 ≤ K) : Fingerprinted V H p K := by
  refine ⟨fun _ => ∅,fun _ => C,?_⟩
  intro I sub free
  exact ⟨empty_subset _,contains I sub free,within,cover,by simpa using capacity,fun _ _ _ => rfl⟩

theorem branch {V L : Edge} {H : Graph} {s : ℕ} {p K Ky Kn : ℝ}
    (yes : Fingerprinted V (update H (links H s L)) p Ky)
    (no : Fingerprinted V (update H {L}) p Kn)
    (yesCost : (L.card:ℝ)+Ky ≤ K) (noCost : Kn ≤ K) : Fingerprinted V H p K := by
  classical
  obtain ⟨gy,cy,yp⟩ := yes
  obtain ⟨gn,cn,np⟩ := no
  let g (I : Edge) := if L⊆I then L∪gy I else gn I
  let c (I : Edge) := if L⊆I then cy I else cn I
  refine ⟨g,c,?_⟩
  intro I sub free
  by_cases inc : L⊆I
  · have res := yp I sub (independent_update free (independent_links s free inc))
    have geq : g I=L∪gy I := if_pos inc
    have ceq : c I=cy I := if_pos inc
    have members := union_subset inc res.fingerprint
    refine ⟨geq ▸ members,ceq ▸ res.inside,ceq ▸ res.vertices,?_,?_,?_⟩
    · rw [ceq]
      exact covered_trans (fun A ha => update_covers H (links H s L) ⟨A,ha,Subset.rfl⟩) res.cheap
    · rw [geq]
      calc
        ((L∪gy I).card:ℝ) ≤ L.card+(gy I).card := by exact_mod_cast card_union_le L (gy I)
        _ ≤ (L.card:ℝ)+Ky := add_le_add le_rfl res.small
        _ ≤ _ := yesCost
    · intro J gj ji
      rw [geq] at gj
      have li : L⊆J := (subset_union_left (s₂:=gy I)).trans gj
      have small : gy I⊆J := (subset_union_right (s₁:=L)).trans gj
      simpa only [c,if_pos inc,if_pos li] using res.stable J small ji
  · have res := np I sub (independent_update free (independent_reject inc))
    have geq : g I=gn I := if_neg inc
    have ceq : c I=cn I := if_neg inc
    refine ⟨geq ▸ res.fingerprint,ceq ▸ res.inside,ceq ▸ res.vertices,?_,?_,?_⟩
    · rw [ceq]
      exact covered_trans (fun A ha => update_covers H {L} ⟨A,ha,Subset.rfl⟩) res.cheap
    · rw [geq]
      exact res.small.trans noCost
    · intro J gj ji
      rw [geq] at gj
      have li : ¬ L ⊆ J := fun h => inc (h.trans ji)
      simpa only [c,if_neg inc,if_neg li] using res.stable J gj ji

/-- A finite family with a container map indexed by its fingerprints. -/
def ContainerFamily (V : Edge) (H : Graph) (p K : ℝ) : Prop :=
  ∃ T : Graph, ∃ f : Edge → Edge,
    (∀ I ⊆ V, Independent H I → ∃ S ∈ T, S ⊆ I ∧ I ⊆ f S) ∧
    ∀ S ∈ T, S ⊆ V ∧ (S.card:ℝ) ≤ K ∧ f S ⊆ V ∧ CoveredCheaply H p (f S)

theorem decode {V : Edge} {H : Graph} {p K : ℝ} (result : Fingerprinted V H p K) :
    ContainerFamily V H p K := by
  classical
  obtain ⟨g,c,out⟩ := result
  let valid := V.powerset.filter (Independent H)
  refine ⟨valid.image g,c,?_,?_⟩
  · intro I sub free
    have spec := out I sub free
    have same := spec.stable (g I) Subset.rfl spec.fingerprint
    exact ⟨g I,mem_image.mpr ⟨I,mem_filter.mpr ⟨mem_powerset.mpr sub,free⟩,rfl⟩,spec.fingerprint,
      same ▸ spec.inside⟩
  · intro S hs
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨iv,free⟩ := mem_filter.mp hi
    have sub := mem_powerset.mp iv
    have res := out I sub free
    rw [res.stable (g I) Subset.rfl res.fingerprint]
    exact ⟨res.fingerprint.trans sub,res.small,res.vertices,res.cheap⟩

#print axioms branch
#print axioms decode
end CamposSamotij
