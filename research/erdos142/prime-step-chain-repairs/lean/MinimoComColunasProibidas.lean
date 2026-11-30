import ContagemDeColunasProibidas

/-! Exact minimum and multiplicity for p-windows with an arbitrary forbidden
palette. When all tail columns are forbidden the last window forces a point
in the partial tile, so one can complete that tile to length p. -/
namespace Erdos142WindowTiling
open Finset
set_option maxHeartbeats 1700000

abbrev Legal (p : ℕ) (F H : Finset ℕ) := ∀ y∈H,y%p∉F
abbrev AtCost (p n c : ℕ) (F : Finset ℕ) :=
  { H : Finset ℕ // Hits p n H ∧ H.card=c ∧ Legal p F H }

theorem tile_lower {p q t : ℕ} {H : Finset ℕ} (hits : Hits p (q*p+t) H) : q≤H.card := by
  have sub : range q⊆H.image (fun y => y/p) := by
    intro i hi
    have small:=mem_range.mp hi
    have cap:=Nat.mul_le_mul_right p (show i+1 ≤ q by omega)
    rw [Nat.add_mul,Nat.one_mul] at cap
    obtain ⟨y,hy,lo,up⟩:=hits (i*p) (by omega)
    exact mem_image.mpr ⟨y,hy,Nat.div_eq_of_lt_le lo (by rw [Nat.add_mul,Nat.one_mul];omega)⟩
  simpa using (card_le_card sub).trans card_image_le

theorem attainable {p q t : ℕ} (tp : t<p) {F : Finset ℕ} (exists_ : (eligible p t F).Nonempty) :
    ∃ H : Finset ℕ, Hits p (q*p+t) H ∧ H.card=q ∧ Legal p F H := by
  obtain ⟨a,ha⟩:=exists_
  exact ⟨_,(classify tp F _).mpr ⟨fun _ => a,fun _ _ _ => le_rfl,fun _ => ha,rfl⟩⟩

theorem complete_last_tile {p q t : ℕ} (tp : t<p) (positive : 0<q) {F H : Finset ℕ}
    (empty : eligible p t F=∅) (legal : Legal p F H) :
    Hits p (q*p+t) H ↔ Hits p ((q+1)*p) H := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  change Hits p ((r+1)*p+t) H ↔ Hits p ((r+1+1)*p) H
  have next : (r+1)*p=r*p+p := by rw [Nat.add_mul,Nat.one_mul]
  have next' : (r+1+1)*p=(r+1)*p+p := by rw [Nat.add_mul (r+1) 1 p,Nat.one_mul]
  constructor
  · intro hit
    obtain ⟨y,hy,lo,hi⟩:=hit (r*p+t) (by omega)
    have lowcol : y%p<t := by
      by_contra! after
      have member : y%p∈eligible p t F := mem_sdiff.mpr
        ⟨mem_Ico.mpr ⟨after,Nat.mod_lt _ (by omega)⟩,legal _ hy⟩
      rw [empty] at member
      exact notMem_empty _ member
    have inLast : (r+1)*p≤y := by
      by_contra! earlier
      have row : y/p=r := Nat.div_eq_of_lt_le (by omega) (by omega)
      have write:=Nat.div_add_mod y p
      rw [row,Nat.mul_comm p r] at write
      omega
    intro s hs
    by_cases fits : s+p≤(r+1)*p+t
    · exact hit s fits
    · exact ⟨y,hy,by omega,by omega⟩
  · intro hit s hs
    exact hit s (by omega)

/-- In the case of an empty allowed tail, all q+1 optimal holes are indexed
by a decreasing sequence of offsets in the entire permitted palette. -/
theorem minimum_empty_tail {p q t : ℕ} (tp : t<p) (positive : 0<q) (F : Finset ℕ)
    (empty : eligible p t F=∅) (has : (eligible p 0 F).Nonempty) :
    (∀ H : Finset ℕ, Hits p (q*p+t) H → Legal p F H → q+1≤H.card) ∧
    (∃ H : Finset ℕ, Hits p (q*p+t) H ∧ H.card=q+1 ∧ Legal p F H) ∧
    Nat.card (AtCost p (q*p+t) (q+1) F)=((eligible p 0 F).card+q).choose (q+1) := by
  have tp0 : 0<p := by omega
  have same (H : Finset ℕ) : (Hits p (q*p+t) H ∧ H.card=q+1 ∧ Legal p F H) ↔
      (Hits p ((q+1)*p+0) H ∧ H.card=q+1 ∧ Legal p F H) := by
    simp only [Nat.add_zero]
    exact ⟨fun ⟨h,c,l⟩ => ⟨(complete_last_tile tp positive empty l).mp h,c,l⟩,
      fun ⟨h,c,l⟩ => ⟨(complete_last_tile tp positive empty l).mpr h,c,l⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro H hit legal
    apply tile_lower (t:=0)
    simpa using (complete_last_tile tp positive empty legal).mp hit
  · obtain ⟨H,h⟩:=attainable (q:=q+1) tp0 has
    exact ⟨H,(same H).mpr h⟩
  · have eq : AtCost p (q*p+t) (q+1) F=Families p (q+1) 0 F := by
      unfold AtCost Families
      congr 1
      funext H
      exact propext (same H)
    rw [eq,count_families tp0]
    congr 1

theorem minimum_nonempty_tail {p q t : ℕ} (tp : t<p) (F : Finset ℕ) (has : (eligible p t F).Nonempty) :
    (∀ H : Finset ℕ, Hits p (q*p+t) H → q≤H.card) ∧
    (∃ H : Finset ℕ, Hits p (q*p+t) H ∧ H.card=q ∧ Legal p F H) ∧
    Nat.card (AtCost p (q*p+t) q F)=((eligible p t F).card+q-1).choose q :=
  ⟨fun _ h => tile_lower h,attainable tp has,count_families tp F⟩

#print axioms minimum_empty_tail
#print axioms minimum_nonempty_tail
end Erdos142WindowTiling
