import RigidezPorBlocosDisjuntos
import ColunaRegularComPassoCoprimo

/-! A sufficient condition for exact mixed van der Waerden numbers
with one long color, including uniqueness of its support. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142Composite Erdos142MixedPlateau
set_option maxHeartbeats 1500000

def Enough (s m d c : ℕ) : Prop :=
  m*c < s+m+2*m ∨ (m*(2*d+1) ≤ s+m ∧ m*(3*d+1) < s+m+2*m)

theorem full_support {s m d c n : ℕ} {H : Finset ℕ}
    (kp : 0 < s+m) (d2 : 2 ≤ d) (dc : d < c)
    (cover : CoveredAbove s (s+m) d) (enough : Enough s m d c) (ends : n+1=c*s+2*m)
    (fit : H⊆Icc 1 n) (hit : hits (s+m) n H) (size : H.card=c-1) : H=regularSites s m c := by
  obtain ⟨y,ord⟩:=ordered_exists (by omega) fit size
  have short:=every_gap_short ord kp hit cover d2 dc ends.ge enough
  have points:=fixed_positions ord kp hit ends short
  ext x;constructor
  · intro hx
    obtain ⟨i,i1,ic,rfl⟩:=ord.support.mp hx
    rw [points i i1 ic];exact regular_mem i1 ic
  · intro hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨i1,ic⟩:=mem_Icc.mp hi
    exact ord.support.mpr ⟨i,i1,by omega,points i i1 (by omega)⟩

theorem restrict_cost {n c k : ℕ} {Q H : Finset ℕ} (c2 : 2 ≤ c) (cn : c-1 ≤ n)
    (size : Q.card=c-1) (outside : ∃ x∈Icc 1 n,x∉Q)
    (classified : ∀ F : Finset ℕ,F⊆Icc 1 n → hits k n F → F.card=c-1 → F⊆Q)
    (fit : H⊆Icc 1 n) (hit : hits k n H) (few : H.card < c) : H=Q := by
  have extend {T : Finset ℕ} (box : T⊆Icc 1 n) (cost : T.card ≤ c-1) (ht : H⊆T) : T⊆Q := by
    obtain ⟨F,tf,fb,sz⟩:=exists_subsuperset_card_eq box cost (by simpa using cn : c-1 ≤ (Icc 1 n).card)
    have meets : hits k n F := by
      intro e he;obtain ⟨i,ik,m⟩:=hit e he;exact ⟨i,ik,tf (ht m)⟩
    exact tf.trans (classified F fb meets sz)
  have incl:=extend fit (by omega) (Subset.rfl : H⊆H)
  by_cases full : H.card=c-1
  · exact eq_of_subset_of_card_le incl (by rw [full,size])
  obtain ⟨x,box,absent⟩:=outside
  have cost:=card_insert_le x H
  exact False.elim (absent (extend (T:=insert x H) (insert_subset box fit) (by omega) (subset_insert ..) (mem_insert_self ..)))

theorem exact_mixed_upper {s m d c : ℕ} (s1 : 0 < s) (m2 : 2 ≤ m) (d2 : 2 ≤ d)
    (dc : d < c) (cover : CoveredAbove s (s+m) d) (enough : Enough s m d c) :
    w₂ (s+m) c ≤ c*s+2*m := by
  let n:=c*s+2*m
  have cn : c ≤ n := (Nat.le_mul_of_pos_right c s1).trans (Nat.le_add_right ..)
  apply mixed_le_of_no_hit (by omega) cn
  intro H fit hit few
  obtain ⟨F,hf,fb,sz⟩:=exists_subsuperset_card_eq fit (show H.card ≤ c-1 by omega)
    (by simpa using (show c-1 ≤ n by omega) : c-1 ≤ (Icc 1 n).card)
  have met : hits (s+m) n F := by
    intro e he;obtain ⟨i,ik,q⟩:=hit e he;exact ⟨i,ik,hf q⟩
  obtain ⟨y,h⟩:=ordered_exists (by omega) fb sz
  have short:=every_gap_short h (by omega) met cover d2 dc (show c*s+2*m ≤ n+1 by dsimp only [n];omega) enough
  have cap:=length_cap h (by omega) met (by omega) short
  dsimp only [n] at cap;omega

theorem exact_mixed {s m d c : ℕ} (m2 : 2 ≤ m) (ms : m ≤ s) (d2 : 2 ≤ d)
    (dc : d < c) (cover : CoveredAbove s (s+m) d) (units : ∀ e,0 < e → e < c → e.Coprime s)
    (enough : Enough s m d c) : w₂ (s+m) c=c*s+2*m :=
  Nat.le_antisymm (exact_mixed_upper (by omega) m2 d2 dc cover enough) (regular_lower m2 ms (by omega) units)

theorem only_regular {s m d c : ℕ} (m2 : 2 ≤ m) (ms : m ≤ s) (d2 : 2 ≤ d)
    (dc : d < c) (cover : CoveredAbove s (s+m) d) (units : ∀ e,0 < e → e < c → e.Coprime s)
    (enough : Enough s m d c) {H : Finset ℕ} (fit : H⊆Icc 1 (c*s+2*m-1))
    (hit : hits (s+m) (c*s+2*m-1) H) (few : H.card < c) : H=regularSites s m c := by
  obtain ⟨_,sz,_⟩:=regular_valid m2 ms (by omega) units
  have big:=Nat.le_mul_of_pos_right c (show 0 < s by omega)
  apply restrict_cost (by omega) (by omega) sz _ _ fit hit few
  · refine ⟨1,mem_Icc.mpr ⟨by decide,by omega⟩,?_⟩
    intro mem;obtain ⟨i,_,eq⟩:=mem_image.mp mem;omega
  · intro F box met cost
    exact (full_support (by omega : 0 < s+m) d2 dc cover enough (by omega) box met cost).subset

#print axioms exact_mixed
#print axioms only_regular
end Erdos142OrderedSites
