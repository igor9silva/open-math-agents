import UnitTripleComparison

/-! Finite blocks can vary between sites of one residue class. Alignment
of second differences transfers a forbidden progression to the index set
or to the single block in which all its terms lie. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0

def blocks (T : Finset ℕ) (D : ℕ → Finset ℕ) := T.biUnion fun t =>
  (D t).image fun j => t+j

theorem mem_blocks {T : Finset ℕ} {D : ℕ → Finset ℕ} {x : ℕ} :
    x ∈ blocks T D ↔ ∃ t∈T, ∃ j∈D t, x=t+j := by
  simp only [blocks,mem_biUnion,mem_image]
  constructor
  · rintro ⟨t,ht,j,hj,e⟩; exact ⟨t,ht,j,hj,e.symm⟩
  · rintro ⟨t,ht,j,hj,e⟩; exact ⟨t,ht,j,hj,e.symm⟩

private theorem unwrap {q L x y z i j k : ℕ} (size : 2*L<q) (hi : i≤L) (hj : j≤L) (hk : k≤L)
    (xy : x ≡ y [MOD q]) (zy : z ≡ y [MOD q]) (e : (x+i)+(z+k)=2*(y+j)) : i+k=2*j := by
  have left : x+z ≡ 2*y [MOD q] := by simpa [two_mul] using xy.add zy
  have total : (x+z)+(i+k) = 2*y+2*j := by omega
  have both : (x+z)+(i+k) ≡ 2*y+2*j [MOD q] := total ▸ Nat.ModEq.refl _
  have small := left.add_left_cancel both
  change (i+k)%q=(2*j)%q at small
  rwa [Nat.mod_eq_of_lt (by omega : i+k<q),Nat.mod_eq_of_lt (by omega : 2*j<q)] at small

private theorem constant {T : Finset ℕ} (safe : Free T) {x y z u : ℕ}
    (hx : x∈T) (hy : y∈T) (hz : z∈T) (hu : u∈T)
    (first : x+z=2*y) (second : y+u=2*z) : x=y ∧ y=z ∧ z=u := by
  rcases lt_trichotomy x y with less|eq|more
  · exfalso
    have d : 0<y-x := by omega
    exact safe x (y-x) d ⟨hx,(by convert hy using 1; omega),
      (by convert hz using 1; omega),(by convert hu using 1; omega)⟩
  · omega
  · exfalso
    have d : 0<x-y := by omega
    exact safe u (x-y) d ⟨hu,(by convert hz using 1; omega),
      (by convert hy using 1; omega),(by convert hx using 1; omega)⟩

theorem free_blocks {T : Finset ℕ} {D : ℕ → Finset ℕ} {q r L : ℕ} (size : 2*L<q)
    (base : Free T) (congruent : ∀ t∈T,t%q=r) (localFree : ∀ t∈T,Free (D t))
    (short : ∀ t∈T, ∀ j∈D t,j≤L) : Free (blocks T D) := by
  intro a d pos hit
  obtain ⟨w,hw,i,hi,ew⟩ := mem_blocks.mp hit.1
  obtain ⟨x,hx,j,hj,ex⟩ := mem_blocks.mp hit.2.1
  obtain ⟨y,hy,k,hk,ey⟩ := mem_blocks.mp hit.2.2.1
  obtain ⟨z,hz,l,hl,ez⟩ := mem_blocks.mp hit.2.2.2
  have congr {u v : ℕ} (uT : u∈T) (vT : v∈T) : u ≡ v [MOD q] :=
    (congruent u uT).trans (congruent v vT).symm
  have h1 := unwrap size (short _ hw _ hi) (short _ hx _ hj) (short _ hy _ hk)
    (congr hw hx) (congr hy hx) (by omega)
  have h2 := unwrap size (short _ hx _ hj) (short _ hy _ hk) (short _ hz _ hl)
    (congr hx hy) (congr hz hy) (by omega)
  obtain ⟨rfl,rfl,rfl⟩ := constant base hw hx hy hz (by omega) (by omega)
  have same := constant (localFree _ hw) hi hj hk hl h1 h2
  omega

#print axioms free_blocks
end ParallelTriples.Patterns
