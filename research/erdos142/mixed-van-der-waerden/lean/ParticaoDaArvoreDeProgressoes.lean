import OpcoesDasFaixas

/-! A certificate may cut the search tree at any progression. A witness
would survive in at least one child, so independent kernel proofs for all
the children suffice. The computation of the children is itself checked. -/
namespace Erdos142DomainProof
open Erdos142MissingSites Erdos142HoleScan

theorem split_excludes {p n a d : ℕ} {F : Family} {children : List Family}
    (bounds : valid p n (a,d)) (branch : choicesAt (edge p a d) F=children)
    (each : ∀ G∈children,¬survives p n G) : ¬survives p n F := by
  rintro ⟨xs,picked,hits_⟩
  obtain ⟨G,found,keep⟩ := selection_split picked (hits_ (a,d) bounds)
  exact each G (branch ▸ found) ⟨xs,keep,hits_⟩

#print axioms split_excludes
end Erdos142DomainProof
