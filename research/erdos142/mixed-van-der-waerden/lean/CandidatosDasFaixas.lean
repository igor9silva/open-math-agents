import OpcoesDeUmTracoReal
import DistribuicaoDasDuasSobras
import CertificadosDePassos
import RigidezDoPlatoPrimo

/-! Any hypothetical hitting set of size p+1 is represented by one
of the certified row-domain tables. The tables suffice to settle the
original mixed number without auxiliary assumptions. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

def Piece (p : ℕ) (H : Finset ℕ) (u v : ℕ) (D : Domain) := ∃ z∈D,
  ∀ x∈H,1≤x → u≤row p x → row p x<v → z.testBit x=true

def Pieces (p : ℕ) (H : Finset ℕ) (u v : ℕ) (F : Family) := ∃ xs,Selection xs F ∧
  ∀ x∈H,1≤x → u≤row p x → row p x<v → ∃ z∈xs,z.testBit x=true

theorem done_rows (p : ℕ) (H : Finset ℕ) (v : ℕ) : Pieces p H v v [] :=
  ⟨[],List.Forall₂.nil,fun _ _ _ lo hi => False.elim (by omega)⟩

theorem add_piece {p u v w : ℕ} {H : Finset ℕ} {D : Domain} {F : Family}
    (first : Piece p H u v D) (later : Pieces p H v w F) : Pieces p H u w (D::F) := by
  obtain ⟨z,zd,bit⟩ := first;obtain ⟨xs,choice,bits_⟩ := later
  refine ⟨z::xs,List.Forall₂.cons zd choice,?_⟩
  intro x hx x1 lo hi
  by_cases in_ : row p x<v
  · exact ⟨z,List.mem_cons_self,bit x hx x1 lo in_⟩
  · obtain ⟨q,qm,qbit⟩ := bits_ x hx x1 (by omega) hi
    exact ⟨q,List.mem_cons_of_mem _ qm,qbit⟩

theorem row_family_covers {p cap a b : ℕ} {H : Finset ℕ} (prime : p.Prime) (pp : 3 ≤ p)
    (fit : H⊆Icc 1 ((p-1)*p+3)) (hit : hits p ((p-1)*p+3) H) (cheap : H.card≤p+1)
    (ab : a ≤ b) (br : b ≤ p-1) (quota : ∀ i,(rowHoles p i H).card ≤ rowQuota (p-1) a b i)
    (impossible : cap+1<p → ¬StepCover p (cap+1) 3) :
    survives p ((p-1)*p+3) (rowFamily p cap a b) := by
  let R := p-1
  have run {u v : ℕ} (uv : u≤v) (vr : v≤R) (clear : ∀ i, u ≤ i → i<v → i≠a ∧ i≠b) :
      Piece p H u v (singleDomain p cap u (v-u)) := by
    have eq : u+(v-u)=v := by omega
    have bound : u+(v-u) ≤ p-1 := by rw [eq];exact vr
    have one (i : ℕ) (iv : i<v-u) : (rowHoles p (u+i) H).card=1 := by
      obtain ⟨na,nb⟩ := clear (u+i) (by omega) (by omega)
      have q := quota (u+i)
      have ir : u+i < p-1 := by change v ≤ p-1 at vr;omega
      simp only [rowQuota,if_pos ir,if_neg (Ne.symm na),if_neg (Ne.symm nb),Nat.add_zero] at q
      have non := card_pos.mpr (row_nonempty prime.pos (Nat.le_add_right ((p-1)*p) 3) ir hit);omega
    obtain ⟨z,mem,cov⟩ := single_option prime pp bound hit cheap one impossible
    exact ⟨z,mem,fun x hx x1 l h => cov x hx x1 l (by omega)⟩
  have cell {i w k : ℕ} (size : (rowHoles p i H).card ≤ k) (wk : k≤w)
      (upper : ∀ x∈rowHoles p i H,x ≤ i*p+w) : Piece p H i (i+1) (severalDomain p i w k) := by
    have loc (x : ℕ) (hx : x∈rowHoles p i H) : i*p<x ∧ x ≤ i*p+w :=
      ⟨(mem_Icc.mp (mem_inter.mp hx).2).1,upper x hx⟩
    obtain ⟨z,mem,yes⟩ := several_option loc size wk
    refine ⟨z,mem,?_⟩;intro x hx x1 lo hi
    exact yes x ((window_iff prime.pos x1).mpr ⟨hx,lo,hi⟩)
  have full (i k : ℕ) (ir : i<R) (q : rowQuota R a b i ≤ k) (kp : k≤p) :
      Piece p H i (i+1) (severalDomain p i p k) := cell ((quota i).trans q) kp (fun x hx => by
        have e := (mem_Icc.mp (mem_inter.mp hx).2).2;simpa only [Nat.succ_mul] using e)
  have tail (k : ℕ) (q : rowQuota R a b R ≤ k) (small : k ≤ 3) :
      Piece p H R (R+1) (severalDomain p R 3 k) := cell ((quota R).trans q) small
        (fun x hx => (mem_Icc.mp (fit (mem_inter.mp hx).1)).2)
  have ar : a≤R := ab.trans br
  have first : Piece p H 0 a (singleDomain p cap 0 a) := by
    simpa only [Nat.sub_zero] using run (u:=0) (v:=a) (by omega) ar (fun i lo hi => ⟨by omega,by omega⟩)
  have assemble : Pieces p H 0 (R+1) (rowFamily p cap a b) := by
    change Pieces p H 0 (R+1) (if a=R then _ else if a=b then _ else if b=R then _ else _)
    by_cases endA : a=R
    · rw [if_pos endA];have endB : b=R := by omega
      rw [endA] at first
      exact add_piece first (add_piece (tail 2 (by simp [rowQuota,endA,endB]) (by decide)) (done_rows ..))
    rw [if_neg endA]
    by_cases same : a=b
    · rw [if_pos same]
      have room : a < R := by omega
      have mid := run (u:=a+1) (v:=R) (by omega) le_rfl (fun i l h => ⟨by omega,by omega⟩)
      exact add_piece first (add_piece (full a 3 room (by simp [rowQuota,room,same.symm]) pp)
        (add_piece mid (add_piece (tail 0 (by simp [rowQuota,endA,show b≠R by omega]) (by decide)) (done_rows ..))))
    rw [if_neg same]
    have room : a<R := by omega
    have firstCut := full a 2 room (by simp [rowQuota,room,Ne.symm same]) (by omega)
    by_cases endB : b=R
    · rw [if_pos endB]
      have mid := run (u:=a+1) (v:=R) (by omega) le_rfl (fun i l h => ⟨by omega,by omega⟩)
      exact add_piece first (add_piece firstCut (add_piece mid
        (add_piece (tail 1 (by simp [rowQuota,endA,endB]) (by decide)) (done_rows ..))))
    · rw [if_neg endB]
      have bR : b<R := by omega
      have mid := run (u:=a+1) (v:=b) (by omega) br (fun i l h => ⟨by omega,by omega⟩)
      have last_ := run (u:=b+1) (v:=R) (by omega) le_rfl (fun i l h => ⟨by omega,by omega⟩)
      have second := full b 2 bR (by simp [rowQuota,bR,same]) (by omega)
      exact add_piece first (add_piece firstCut (add_piece mid (add_piece second (add_piece last_
        (add_piece (tail 0 (by simp [rowQuota,endA,endB]) (by decide)) (done_rows ..))))))
  obtain ⟨xs,choice,cov⟩ := assemble
  exact ⟨xs,choice,admissible_of_covered hit (fun x hx => cov x hx (mem_Icc.mp (fit hx)).1 (Nat.zero_le _)
    (by have := row_within pp (fit hx);omega))⟩

/-- It suffices to exclude hitting sets of exact size p+1 with their
two surplus row labels in increasing order. -/
theorem maran_of_allocations {p : ℕ} (prime : p.Prime) (pp : 3 ≤ p)
    (reject : ∀ {H : Finset ℕ} {a b : ℕ}, H ⊆ Icc 1 ((p-1)*p+3) → hits p ((p-1)*p+3) H →
      H.card=p+1 → a≤b → b≤p-1 →
      (∀ i,(rowHoles p i H).card ≤ rowQuota (p-1) a b i) → False) :
    w₂ p (p+2)=p*(p-1)+3 := by
  apply (fixed_offset prime pp 2).mpr
  change r p (p*(p-1)+3)=(p-1)^2
  apply plateau_of_no_transversal prime
  intro H fit hit budget
  have hp := Nat.le_mul_of_pos_left p (show 0<p-1 by omega)
  have size : p+1 ≤ (Icc 1 ((p-1)*p+3)).card := by simp;omega
  obtain ⟨K,HK,Kfit,Ksize⟩ := exists_subsuperset_card_eq fit (by omega : H.card ≤ p+1) size
  have KH : hits p ((p-1)*p+3) K := by
    intro e good;obtain ⟨i,ip,m⟩ := hit e good;exact ⟨i,ip,HK m⟩
  obtain ⟨a,b,ab,br,quota⟩ := allocate_two pp Kfit KH Ksize
  exact reject Kfit KH Ksize ab br quota

theorem finite_maran {p cap : ℕ} (prime : p.Prime) (pp : 3 ≤ p)
    (capProof : cap+1<p → ¬StepCover p (cap+1) 3)
    (exhausted : ∀ {a b : ℕ},a≤b → b<p → ¬survives p ((p-1)*p+3) (rowFamily p cap a b)) :
    w₂ p (p+2)=p*(p-1)+3 := by
  apply maran_of_allocations prime pp
  intro H a b fit hit count ab br quota
  exact exhausted ab (by omega) (row_family_covers prime pp fit hit count.le ab br quota capProof)

#print axioms finite_maran
end Erdos142DomainProof
