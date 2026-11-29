import ComprimentoDaJanelaDiagonal

/-! Reflection and row accounting in the original row partition. This lets
both orientations of a diagonal charge surplus to the same rows. -/
namespace Erdos142Diagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2200000

def flip (N x : ℕ) := N+1-x
def reflected (N : ℕ) (H : Finset ℕ) := H.image (flip N)

theorem flip_involutive {N x : ℕ} (bound : x ≤ N+1) : flip N (flip N x)=x := by
  unfold flip;omega

theorem reflected_hits {p N : ℕ} {H : Finset ℕ} (pp : 0 < p) (hit : hits p N H) :
    hits p N (reflected N H) := by
  intro e fit;obtain ⟨a,d⟩ := e
  obtain ⟨lo,dp,hi⟩ := fit
  change a+(p-1)*d ≤ N at hi
  change 1 ≤ a at lo
  let start_ := flip N (a+(p-1)*d)
  have valid_ : valid p N (start_,d) := by
    dsimp only [valid,start_,flip];exact ⟨by omega,dp,by omega⟩
  obtain ⟨i,ip,m⟩ := hit _ valid_
  refine ⟨p-1-i,by omega,mem_image.mpr ⟨_,m,?_⟩⟩
  have e := congrArg (·*d) (show p-1-i+i=p-1 by omega)
  simp only [Nat.add_mul] at e
  change flip N (start_+i*d)=a+(p-1-i)*d
  dsimp only [start_,flip];omega

theorem reverse_interval {N l r : ℕ} {H : Finset ℕ} (fit : H⊆Icc 1 N) (one : 0 < l)
    (ends : l ≤ r) (last : r ≤ N) :
    ((reflected N H)∩Icc (flip N r) (flip N l)).card=(H∩Icc l r).card := by
  have eq : reflected N H∩Icc (flip N r) (flip N l)=(H∩Icc l r).image (flip N) := by
    ext y;constructor
    · intro h;obtain ⟨inh,loc⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp inh
      have rng := mem_Icc.mp (fit hx)
      have lim := mem_Icc.mp loc
      dsimp only [flip] at lim
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨by omega,by omega⟩⟩,rfl⟩
    · intro h;obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have rng := mem_Icc.mp (mem_inter.mp hx).2
      refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,mem_Icc.mpr ?_⟩
      dsimp only [flip];omega
  rw [eq,card_image_of_injOn]
  intro x hx y hy eq
  have low := mem_Icc.mp (mem_inter.mp hx).2
  have high := mem_Icc.mp (mem_inter.mp hy).2
  dsimp only [flip] at eq;omega

theorem in_row_span {p l B y : ℕ} (pp : 0 < p) (one : 0 < l)
    (loc : y∈Icc l (l+B*p)) : row p l ≤ row p y ∧ row p y < row p l+(B+1) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp loc
  have mono {a b : ℕ} (h : a ≤ b) : row p a ≤ row p b := Nat.div_le_div_right (Nat.sub_le_sub_right h 1)
  have big := mono hi;rw [rows_touched pp one] at big
  exact ⟨mono lo,by omega⟩

theorem occupants {p l B : ℕ} (H : Finset ℕ) (pp : 0 < p) (one : 0 < l) :
    (H∩Icc l (l+B*p)).card ≤ B+1+rowSurplus p (row p l) (B+1) H := by
  apply le_trans _ (window_by_surplus p (row p l) (B+1) H)
  apply card_le_card;intro y hy
  obtain ⟨mem,loc⟩ := mem_inter.mp hy
  exact (window_iff pp (one.trans_le (mem_Icc.mp loc).1)).mpr ⟨mem,in_row_span pp one loc⟩

theorem free_by_count {x b B q n : ℕ} {H : Finset ℕ} (bp : 0 < b)
    (holes : ∀ k∈Icc 1 B,x+k*b∈H)
    (cost : (H∩Icc (x-q*B) (x+B*b)).card ≤ B+n) : (freeSites x b q B H).card ≤ n := by
  have sub : anchors x b B ⊆ H∩Icc (x-q*B) (x+B*b) := by
    intro y hy;obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have lim := Nat.mul_le_mul_right b (mem_Icc.mp hk).2
    exact mem_inter.mpr ⟨holes k hk,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have num : (anchors x b B).card=B := by
    unfold anchors;rw [card_image_of_injOn,Nat.card_Icc];omega
    intro i hi j hj eq;exact Nat.eq_of_mul_eq_mul_right bp (Nat.add_left_cancel eq)
  have part := card_sdiff_add_card_eq_card sub
  change (freeSites x b q B H).card+(anchors x b B).card=_ at part
  rw [num] at part;omega

#print axioms reflected_hits
#print axioms occupants
end Erdos142Diagonal
