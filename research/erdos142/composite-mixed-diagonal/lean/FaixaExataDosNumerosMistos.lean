import UmaSobraEExtremosEstreitos
import DivisoresEmUmQuarto
import DiagonalUnicaDeLandman

/-! On the near-diagonal strip, the Landman–Robertson–Culver lower bound
is exact. Immediately below it the long color has a unique support. -/
namespace Erdos142NearDiagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
open Erdos142Composite Erdos142CompositeExtremal Erdos142MixedPlateau Erdos142Seven
set_option maxHeartbeats 3000000

def seedLength (p : ℕ) := max 17 ((p+5)/4+1)

theorem seed_geometry (p : ℕ) :
    let C:=seedLength p
    let s:=(C-1)/2
    0<s ∧ p+2 ≤ s*(s+1) ∧ 2*s+1 ≤ C ∧ p+2 ≤ 4*(C-1) ∧ (p+3)/4 ≤ C := by
  let C:=seedLength p
  let s:=(C-1)/2
  change 0<s ∧ p+2 ≤ s*(s+1) ∧ 2*s+1 ≤ C ∧ p+2 ≤ 4*(C-1) ∧ (p+3)/4 ≤ C
  have h₁ : 17 ≤ C := le_max_left ..
  have h₂ : (p+5)/4+1 ≤ C := le_max_right ..
  have sp : 8 ≤ s := by dsimp only [s];omega
  have row : p ≤ 8*s+2 := by dsimp only [s];omega
  have grow:=Nat.mul_le_mul_right s (show 9 ≤ s+1 by omega)
  rw [Nat.mul_comm (s+1) s] at grow
  exact ⟨by omega,by omega,by dsimp only [s];omega,by omega,by omega⟩

theorem sites_eq_column {p colors : ℕ} (lo : 2 ≤ colors) :
    lineSites (p+2) p (colors-1)=column p colors := by
  ext x; constructor
  · intro m;obtain ⟨i,hi,rfl⟩:=mem_image.mp m
    have b:=mem_range.mp hi
    have eq : p+2+i*p=2+(i+1)*p := by ring
    rw [eq];exact column_mem (by omega) (by omega)
  · intro m;obtain ⟨h,hh,rfl⟩:=mem_image.mp m
    obtain ⟨hl,hu⟩:=mem_Icc.mp hh
    have eq:=congrArg (·*p) (Nat.sub_add_cancel hl)
    rw [Nat.add_mul,Nat.one_mul] at eq
    exact mem_image.mpr ⟨h-1,mem_range.mpr (by omega),by omega⟩

theorem only_transversal {p colors N : ℕ} {H : Finset ℕ} (prime : p.Prime) (low : 37 ≤ p)
    (comp : ¬(p+2).Prime) (room : 2*seedLength p+2 ≤ colors) (cp : colors ≤ p)
    (length : colors*p+3 ≤ N) (fit : H⊆Icc 1 N) (hit : hits (p+2) N H) (few : H.card<colors) :
    N=colors*p+3 ∧ H=column p colors := by
  let R:=colors-2
  let C:=seedLength p
  let A:=(p+3)/4
  have rr : R+2=colors := by dsimp only [R];omega
  have ar : R*(p+2)+2*p+4=colors*p+2*colors := by rw [←rr];ring
  have space : R*(p+2)+1 ≤ N := by omega
  obtain ⟨sp,square,long,spread,AC⟩:=seed_geometry p
  have cap : H.card ≤ R+1 := by omega
  obtain ⟨z,hz⟩:=one_surplus_composite_seed prime (by omega) comp (show R*(p+2) ≤ N by omega)
    (show 2*C ≤ R by dsimp only [C];omega) sp square long spread hit cap
  have Cp : 0<C := by dsimp [C,seedLength];omega
  obtain ⟨a,B,m,_,extent,_,chain,left_,right_⟩:=extend_chain fit prime.pos Cp hz
  have Ap : 0<A := by dsimp only [A];omega
  have half : 2*A ≤ p := by dsimp only [A];omega
  have four : 4*A ≤ p+3 := by dsimp only [A];omega
  have AB : A ≤ B := by change A ≤ C at AC;omega
  obtain ⟨first,last_⟩:=sharp_ends (extra:=1) prime (by omega) space Ap half AB fit hit cap chain left_ right_ (no_quarter_cover low)
  have many : colors-1 ≤ B := by
    by_contra! short
    have enough:=Nat.mul_le_mul_right p (show B+2 ≤ colors by omega)
    rw [Nat.add_mul,Nat.two_mul] at enough
    omega
  have incl:=line_sub chain
  have num:=line_card (a:=a) (B:=B) prime.pos
  have card:=card_le_card incl
  have exactB : B=colors-1 := by omega
  have shape:=eq_of_subset_of_card_le incl (by omega : H.card ≤ (lineSites a p B).card)
  have nbig : p+2 ≤ N := by
    have base:=Nat.mul_le_mul_right p (show 1 ≤ colors by omega)
    rw [Nat.one_mul] at base;omega
  have meet (v : ℕ) (v1 : 1 ≤ v) (within : v+p+1 ≤ N) :
      ∃ i j, i<p+2 ∧ j<B ∧ v+i=a+j*p := by
    obtain ⟨i,ib,m⟩:=hit (v,1) ⟨v1,show 0<1 by decide,by change v+(p+2-1)*1 ≤ N;omega⟩
    rw [←shape] at m
    obtain ⟨j,jb,eq⟩:=mem_image.mp m
    exact ⟨i,j,ib,mem_range.mp jb,by simpa [sites] using eq.symm⟩
  obtain ⟨i,j,ib,_,leftEq⟩:=meet 1 (by decide) (by omega)
  obtain ⟨u,v,_,vb,rightEq⟩:=meet (N-(p+1)) (by omega) (by omega)
  have bounded:=Nat.mul_le_mul_right p (show v ≤ R by omega)
  have rel : R*p+2*p=colors*p := by rw [←rr,Nat.add_mul]
  have start : a=p+2 := by omega
  refine ⟨by omega,?_⟩
  rw [←shape,start,exactB,sites_eq_column (by omega)]

theorem near_diagonal_exact {p colors : ℕ} (prime : p.Prime) (low : 37 ≤ p) (comp : ¬(p+2).Prime)
    (room : 2*seedLength p+2 ≤ colors) (cp : colors ≤ p) : w₂ (p+2) colors=colors*p+4 := by
  apply le_antisymm _ (landman_lower prime (by omega) (by omega) cp)
  have lng:=Nat.le_mul_of_pos_right colors prime.pos
  apply mixed_le_of_no_hit (by omega) (by omega)
  intro H fit hit few
  have eq:=(only_transversal prime low comp room cp (by omega) fit hit few).1
  omega

/-- The exact value of the original extremal function throughout complete
intervals between consecutive mixed numbers. -/
theorem near_diagonal_staircase {p colors j : ℕ} (prime : p.Prime) (low : 37 ≤ p) (comp : ¬(p+2).Prime)
    (room : 2*seedLength p+2 ≤ colors) (cp : colors<p) (jp : j<p) :
    r (p+2) (colors*p+4+j)=colors*(p-1)+4+j := by
  let n:=colors*p+4+j
  have a:= near_diagonal_exact prime low comp room cp.le
  have b:= near_diagonal_exact (colors:=colors+1) prime low comp (by omega) (by omega)
  rw [Nat.succ_mul] at b
  have l:=(threshold (k:=p+2) (c:=colors) (n:=n) (by omega)).mp (by dsimp [n];omega)
  have u : holes (p+2) n < colors+1 := by
    by_contra! high
    have wrong:=(threshold (k:=p+2) (by omega)).mpr high
    dsimp [n] at wrong;omega
  have top:=Erdos142ScaleLoss.interval_cap (p+2) n
  have pieces:=congrArg (colors*·) (Nat.sub_add_cancel (show 1 ≤ p by omega))
  rw [Nat.mul_add,Nat.mul_one] at pieces
  unfold holes at l u;change r (p+2) n=_;dsimp only [n] at *;omega

#print axioms only_transversal
#print axioms near_diagonal_exact
#print axioms near_diagonal_staircase
end Erdos142NearDiagonal
