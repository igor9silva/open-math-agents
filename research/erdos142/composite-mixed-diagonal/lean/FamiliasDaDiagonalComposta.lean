import DuasSobrasEmLinhasArbitrarias
import DominiosDoTracoNormalizado
import CandidatosDasFaixas
import TamanhoDasJanelasMarcadas

/-! Associating a choice of masks to any hitting set uses only the row
width, the number of full rows, and the last partial row. -/
namespace Erdos142CompositeFinite
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142DomainProof
set_option maxHeartbeats 2800000

theorem family_choice {p R w a b : ℕ} {H : Finset ℕ} (pp : 3≤p)
    (rw : R≤p) (w2 : 2≤w) (wp : w≤p) (fit : H⊆Icc 1 (R*p+w)) (hit : hits p (R*p+w) H)
    (ab : a≤b) (br : b≤R) (quota : ∀ i,(rowHoles p i H).card ≤ rowQuota R a b i) :
    ∃ xs,Selection xs (family p R w a b) ∧ ∀ x∈H,∃ z∈xs,z.testBit x=true := by
  have kp : 0<p := by omega
  have run {u v : ℕ} (uv : u ≤ v) (vr : v ≤ R) (clear : ∀ i, u ≤ i → i < v → i ≠ a ∧ i ≠ b) :
      Piece p H u v (translatedDomain p u (v-u)) := by
    have one (i : ℕ) (iv : i<v-u) : (rowHoles p (u+i) H).card=1 := by
      obtain ⟨na,nb⟩:=clear (u+i) (by omega) (by omega)
      exact unmarked_single kp (Nat.le_add_right (R*p) w) hit quota (by omega) na nb
    obtain ⟨z,mem,cov⟩:=Erdos142CompositeFinite.single_option kp (by omega : v-u≤p)
      (by omega : u+(v-u)≤R) hit one
    exact ⟨z,mem,fun x hx x1 l h => cov x hx x1 l (by omega)⟩
  have cell {i w k : ℕ} (size : (rowHoles p i H).card ≤ k) (wk : k≤w)
      (upper : ∀ x∈rowHoles p i H,x ≤ i*p+w) : Piece p H i (i+1) (severalDomain p i w k) := by
    have loc (x : ℕ) (hx : x∈rowHoles p i H) : i*p<x ∧ x ≤ i*p+w :=
      ⟨(mem_Icc.mp (mem_inter.mp hx).2).1,upper x hx⟩
    obtain ⟨z,mem,yes⟩ := several_option loc size wk
    refine ⟨z,mem,?_⟩;intro x hx x1 lo hi
    exact yes x ((window_iff kp x1).mpr ⟨hx,lo,hi⟩)
  have full (i k : ℕ) (ir : i<R) (q : rowQuota R a b i ≤ k) (kp : k≤p) :
      Piece p H i (i+1) (severalDomain p i p k) := cell ((quota i).trans q) kp (fun x hx => by
        have e := (mem_Icc.mp (mem_inter.mp hx).2).2;simpa only [Nat.succ_mul] using e)
  have tail (k : ℕ) (q : rowQuota R a b R ≤ k) (small : k ≤ w) :
      Piece p H R (R+1) (severalDomain p R w k) := cell ((quota R).trans q) small
        (fun x hx => (mem_Icc.mp (fit (mem_inter.mp hx).1)).2)
  have ar : a≤R := ab.trans br
  have first : Piece p H 0 a (translatedDomain p 0 a) := by
    simpa only [Nat.sub_zero] using run (u:=0) (v:=a) (by omega) ar (fun i lo hi => ⟨by omega,by omega⟩)
  have assemble : Pieces p H 0 (R+1) (family p R w a b) := by
    change Pieces p H 0 (R+1) (if a=R then _ else if a=b then _ else if b=R then _ else _)
    by_cases endA : a=R
    · rw [if_pos endA];have endB : b=R := by omega
      rw [endA] at first
      exact add_piece first (add_piece (tail 2 (by simp [rowQuota,endA,endB]) (by omega)) (done_rows ..))
    rw [if_neg endA]
    by_cases same : a=b
    · rw [if_pos same]
      have room : a < R := by omega
      have mid := run (u:=a+1) (v:=R) (by omega) le_rfl (fun i l h => ⟨by omega,by omega⟩)
      exact add_piece first (add_piece (full a 3 room (by simp [rowQuota,room,same.symm]) pp)
        (add_piece mid (add_piece (tail 0 (by simp [rowQuota,endA,show b≠R by omega]) (by omega)) (done_rows ..))))
    rw [if_neg same]
    have room : a<R := by omega
    have firstCut := full a 2 room (by simp [rowQuota,room,Ne.symm same]) (by omega)
    by_cases endB : b=R
    · rw [if_pos endB]
      have mid := run (u:=a+1) (v:=R) (by omega) le_rfl (fun i l h => ⟨by omega,by omega⟩)
      exact add_piece first (add_piece firstCut (add_piece mid
        (add_piece (tail 1 (by simp [rowQuota,endA,endB]) (by omega)) (done_rows ..))))
    · rw [if_neg endB]
      have bR : b<R := by omega
      have mid := run (u:=a+1) (v:=b) (by omega) br (fun i l h => ⟨by omega,by omega⟩)
      have last_ := run (u:=b+1) (v:=R) (by omega) le_rfl (fun i l h => ⟨by omega,by omega⟩)
      have second := full b 2 bR (by simp [rowQuota,bR,same]) (by omega)
      exact add_piece first (add_piece firstCut (add_piece mid (add_piece second (add_piece last_
        (add_piece (tail 0 (by simp [rowQuota,endA,endB]) (by omega)) (done_rows ..))))))
  obtain ⟨xs,choice,cov⟩ := assemble
  exact ⟨xs,choice,fun x hx => cov x hx (mem_Icc.mp (fit hx)).1 (Nat.zero_le _)
    (by have := row_within_width kp wp (fit hx);omega)⟩

theorem family_covers {p R w a b : ℕ} {H : Finset ℕ} (pp : 3≤p)
    (rw : R≤p) (w2 : 2≤w) (wp : w≤p) (fit : H⊆Icc 1 (R*p+w)) (hit : hits p (R*p+w) H)
    (ab : a≤b) (br : b≤R) (quota : ∀ i,(rowHoles p i H).card ≤ rowQuota R a b i) :
    survives p (R*p+w) (family p R w a b) := by
  obtain ⟨xs,picked,cover⟩:=family_choice pp rw w2 wp fit hit ab br quota
  exact ⟨xs,picked,admissible_of_covered hit cover⟩

#print axioms family_choice
#print axioms family_covers
end Erdos142CompositeFinite
