import ClassificacaoFinitaDaDiagonal
import DiagonalUnicaDeLandman

/-! For a one-surplus placement, append a new final hole. This puts the
problem in the existing two-surplus normal form, forces one mark in the
last row, and lets the checker use the required endpoint as a unary cut. -/
namespace Erdos142NearDiagonal
open Finset Erdos142DomainProof Erdos142MissingSites Erdos142CompositeFinite
open Erdos142PrimeRigidity Erdos142OptimizerSearch Erdos142CompositeExtremal

def holeList (p c : ℕ) := (List.range (c-1)).map (fun i => 2+(i+1)*p)
def guardLists (p c n : ℕ) := [List.range (n+1),(n+1)::holeList p c]

theorem holeList_spec {p c x : ℕ} : x∈holeList p c ↔ x∈column p c := by
  constructor
  · intro m;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp m
    have ib:=List.mem_range.mp hi
    exact column_mem (by omega) (by omega)
  · intro m;obtain ⟨h,hh,rfl⟩:=mem_image.mp m
    obtain ⟨hl,hu⟩:=mem_Icc.mp hh
    exact List.mem_map.mpr ⟨h-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hl]⟩

theorem add_last {k n : ℕ} {H : Finset ℕ} (hk : 1<k) (hit : hits k n H) :
    hits k (n+1) (insert (n+1) H) := by
  rintro ⟨a,d⟩ ⟨a1,dp,en⟩
  change a+(k-1)*d ≤ n+1 at en
  by_cases old : a+(k-1)*d ≤ n
  · obtain ⟨i,ik,m⟩:=hit (a,d) ⟨a1,dp,old⟩
    exact ⟨i,ik,mem_insert_of_mem m⟩
  · refine ⟨k-1,by omega,?_⟩
    change a+(k-1)*d∈insert (n+1) H
    rw [show a+(k-1)*d=n+1 by omega];exact mem_insert_self ..

theorem forced_last {p c n R w : ℕ} {H : Finset ℕ} (p3 : 3 ≤ p) (count : c=R+2)
    (rk : R ≤ p+2) (w2 : 2 ≤ w) (wp : w ≤ p+2) (eqn : R*(p+2)+w=n+1)
    (fit : H⊆Icc 1 n) (hit : hits (p+2) n H) (size : H.card=c-1)
    (checks : ∀ a ≤ R,¬possible (p+2) (n+1) (guardLists p c n) (family (p+2) R w a R)) :
    H⊆column p c := by
  classical
  by_contra absent
  let P:=insert (n+1) H
  have n1 : n+1∉H := by intro m;have := (mem_Icc.mp (fit m)).2;omega
  have wt : P.card=R+2 := by dsimp only [P];rw [card_insert_of_notMem n1];omega
  have padded : P⊆Icc 1 (n+1) := insert_subset (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (fun x m => mem_Icc.mpr ⟨(mem_Icc.mp (fit m)).1,by have := (mem_Icc.mp (fit m)).2;omega⟩)
  have ph:=add_last (by omega : 1<p+2) hit
  have fitted : P⊆Icc 1 (R*(p+2)+w) := eqn ▸ padded
  have meets : hits (p+2) (R*(p+2)+w) P := eqn ▸ ph
  obtain ⟨a,b,ab,br,quota⟩:=Erdos142CompositeFinite.allocate (by omega) wp fitted meets wt
  have lastRow : row (p+2) (n+1)=R := (row_iff (by omega) (by omega)).mpr
    ⟨by omega,by rw [Nat.succ_mul];omega⟩
  have marker : n+1∈rowHoles (p+2) R P := by
    rw [row_filter (by omega) padded]
    exact mem_filter.mpr ⟨mem_insert_self ..,lastRow⟩
  have lb:=card_pos.mpr (show (rowHoles (p+2) R P).Nonempty from ⟨_,marker⟩)
  have cap:=quota R
  have fixed_ : b=R := by
    by_contra ne
    have aa : a≠R := by omega
    have z : rowQuota R a b R=0 := by simp [rowQuota,ne,aa]
    exact (Nat.not_lt_zero _) (lb.trans_le (cap.trans_eq z))
  subst b
  obtain ⟨xs,choose_,cover⟩:=family_choice (by omega) rk w2 wp fitted meets ab le_rfl quota
  apply checks a ab
  refine ⟨xs,choose_,separates_of_bad padded ph cover ?_⟩
  intro ls mem
  simp only [guardLists,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · intro sub
    have h:=List.mem_toFinset.mp (sub (mem_insert_self .. : n+1∈P))
    exact (Nat.lt_irrefl (n+1)) (List.mem_range.mp h)
  · obtain ⟨x,hx,out⟩:=not_subset.mp absent
    intro sub
    have in_:=List.mem_cons.mp (List.mem_toFinset.mp (sub (mem_insert_of_mem hx)))
    have bound:=(mem_Icc.mp (fit hx)).2
    exact in_.elim (fun eq => by omega) (fun m => out (holeList_spec.mp m))

/-- A complete classification at one length determines the next forcing
length whenever the listed column misses a progression on the extension. -/
theorem close_one_surplus {p c : ℕ} (prime : p.Prime) (p3 : 3 ≤ p) (lo : 2 ≤ c) (cp : c ≤ p)
    (classify : ∀ H : Finset ℕ,H⊆Icc 1 (c*p+3) → hits (p+2) (c*p+3) H →
      H.card=c-1 → H⊆column p c) :
    Erdos142MixedPlateau.w₂ (p+2) c=c*p+4 := by
  let n:=c*p+3
  have good:=column_valid prime p3 lo cp
  have scale:=Nat.le_mul_of_pos_right c prime.pos
  refine le_antisymm (Erdos142Composite.mixed_le_of_no_hit (by omega) (by omega) ?_) (landman_lower prime p3 lo cp)
  intro H _ hit budget
  let K:=H∩Icc 1 n
  have restricted : hits (p+2) n K := by
    rintro ⟨a,d⟩ ⟨a1,dp,en⟩
    change a+(p+2-1)*d ≤ n at en
    obtain ⟨i,ik,m⟩:=hit (a,d) ⟨a1,dp,by change a+(p+2-1)*d ≤ c*p+4;dsimp only [n] at en;omega⟩
    have cmp:=Nat.mul_le_mul_right d (show i ≤ p+2-1 by omega)
    exact ⟨i,ik,mem_inter.mpr ⟨m,mem_Icc.mpr ⟨by change 1 ≤ a+i*d;change 1 ≤ a at a1;omega,
      by change a+i*d ≤ n;omega⟩⟩⟩
  have subKH : K⊆H:=inter_subset_left
  have short:=card_le_card subKH
  have force : K=column p c := by
    have extend {T : Finset ℕ} (in_ : T⊆Icc 1 n) (cost : T.card ≤ c-1) (KT : K⊆T) : T⊆column p c := by
      obtain ⟨Q,inQ,box,sz⟩:=exists_subsuperset_card_eq in_ cost
        (show c-1 ≤ (Icc 1 n).card by simp [n];omega)
      have met : hits (p+2) n Q := by
        intro e ok;obtain ⟨i,ik,m⟩:=restricted e ok
        exact ⟨i,ik,inQ (KT m)⟩
      exact inQ.trans (classify Q box met sz)
    have incl:=extend (T:=K) inter_subset_right (by omega) (fun _ m => m)
    by_cases full : K.card=c-1
    · exact eq_of_subset_of_card_le incl (by rw [good.2.1,full])
    have one:=card_insert_le 1 K
    have wrong:=extend (T:=insert 1 K) (insert_subset (mem_Icc.mpr ⟨by decide,by dsimp [n];omega⟩) inter_subset_right)
      (by omega) (subset_insert ..)
    obtain ⟨h,_,eq⟩:=mem_image.mp (wrong (mem_insert_self ..))
    omega
  have eqKH : K=H := eq_of_subset_of_card_le subKH (by rw [force,good.2.1];omega)
  have base:=Nat.mul_le_mul_right p (show 1 ≤ c by omega)
  rw [Nat.one_mul] at base
  obtain ⟨i,ik,m⟩:=hit (n-p,1) ⟨by change 1 ≤ n-p;dsimp only [n];have:=Nat.mul_le_mul_right p lo;omega,
    show 0<1 by decide,by change n-p+(p+2-1)*1 ≤ c*p+4;dsimp only [n];omega⟩
  rw [←eqKH,force] at m
  obtain ⟨h,hh,eq⟩:=mem_image.mp m
  have cap:=Nat.mul_le_mul_right p (mem_Icc.mp hh).2
  have top:=congrArg (·*p) (Nat.sub_add_cancel (show 1 ≤ c by omega))
  rw [Nat.add_mul,Nat.one_mul] at top
  change 2+h*p=n-p+i*1 at eq
  dsimp only [n] at eq;omega

#print axioms forced_last
#print axioms close_one_surplus
end Erdos142NearDiagonal
