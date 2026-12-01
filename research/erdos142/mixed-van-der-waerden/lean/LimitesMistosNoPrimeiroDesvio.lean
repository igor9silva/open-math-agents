import PrefixosExatosAteOPrimeiroDivisor

/-! Single-interval hole bounds at the two mixed van der Waerden thresholds.
These specialize §3, II(ii) and IV(i) of Landman, Robertson and Culver;
the arguments here use disjoint consecutive blocks and adjacent translated intervals. -/
namespace Erdos142FirstThreshold
open Finset Erdos142Seven Erdos142MixedThreshold Erdos142TernaryAssembly
set_option maxHeartbeats 2500000

theorem capacity {k H q : ℕ} (hk : 1 < k)
    (necessary : ∀ A : Set ℕ,A.IsAPOfLengthFree k → q ≤ (gaps A 1 H).card) :
    r k H ≤ H-q := by
  classical
  obtain ⟨S,fit,safe,size⟩ := ProgressionProduct.extremizer hk H
  have need := necessary S safe
  have census := (Icc 1 H).card_filter_add_card_filter_not (fun x : ℕ => x∈S)
  have eq : (Icc 1 H).filter (fun x : ℕ => x∈S)=S := by ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨fit hx,hx⟩⟩
  have holeEq : (Icc 1 H).filter (fun x : ℕ => x∉S)=gaps (S:Set ℕ) 1 H := by
    ext x; simp only [mem_filter,mem_Icc,in_gap,mem_coe,and_assoc]
  rw [eq,holeEq,Nat.card_Icc] at census
  change S.card=r k H at size
  omega

private theorem blocks {m : ℕ} (hm : 1 < m) {A : Set ℕ} (safe : A.IsAPOfLengthFree m) (a j : ℕ) :
    j ≤ (gaps A (a+1) (a+j*m)).card := by
  classical
  induction j with
  | zero => omega
  | succ j old =>
    have absent := (free_iff hm _).mp safe (a+j*m+1) 1 (by decide)
    push Not at absent
    obtain ⟨i,hi,hole⟩ := absent
    simp only [Nat.mul_one] at hole
    let x := a+j*m+1+i
    have separate : x∉gaps A (a+1) (a+j*m) := fun h => by have z := (in_gap.mp h).2.1; dsimp [x] at z; omega
    have fits : insert x (gaps A (a+1) (a+j*m))⊆gaps A (a+1) (a+(j+1)*m) := by
      rw [Nat.succ_mul]
      intro y hy
      rcases mem_insert.mp hy with e|h
      · subst y
        exact in_gap.mpr ⟨by dsimp [x]; omega,by dsimp [x]; omega,hole⟩
      · obtain ⟨lo,hi,out⟩ := in_gap.mp h
        exact in_gap.mpr ⟨lo,by omega,out⟩
    have count := card_le_card fits
    rw [card_insert_of_notMem separate] at count
    omega

theorem odd_threshold {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (div : q∣m) :
    r m (q*(m-1)+1) ≤ q*(m-1)+1-q := by
  classical
  apply capacity hm
  intro A safe
  have absent := (free_iff hm _).mp safe 1 q (by omega)
  push Not at absent
  obtain ⟨i,hi,out⟩ := absent
  obtain ⟨t,et⟩ := div
  have tp : 0 < t := Nat.pos_of_mul_pos_left (et ▸ (show 0 < m by omega))
  let j := i/t
  have split := Nat.mod_add_div i t
  have rem := Nat.mod_lt i tp
  have jq : j < q := (Nat.div_lt_iff_lt_mul tp).mpr (et ▸ hi)
  let H := q*(m-1)+1
  let x := 1+i*q
  let L := gaps A 1 (j*m)
  let R := gaps A (x+1) (x+(q-1-j)*m)
  have lcost : j ≤ L.card := by simpa [L] using blocks hm safe 0 j
  have rcost := blocks hm safe x (q-1-j)
  change q-1-j ≤ R.card at rcost
  have xp : x=j*m+(i%t)*q+1 := by
    change i%t+t*j=i at split
    dsimp [x]
    calc
      _ = 1+(i%t+t*j)*q := by rw [split]
      _ = j*m+(i%t)*q+1 := by rw [et]; ring
  have small := Nat.mul_le_mul_right q (show i%t+1 ≤ t by omega)
  rw [Nat.succ_mul,←Nat.mul_comm q t,←et] at small
  have bound : x+(q-1-j)*m ≤ H := by
    have before := congrArg (·*m) (show (q-1-j)+j+1=q by omega)
    have after := congrArg (q*·) (show m-1+1=m by omega)
    simp only [Nat.add_mul,Nat.one_mul] at before
    simp only [Nat.mul_add,Nat.mul_one] at after
    dsimp [H]; omega
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro y yl yr
    have low := (in_gap.mp yr).1
    have high := (in_gap.mp yl).2.1
    omega
  have outside : x∉L∪R := by
    intro h
    rcases mem_union.mp h with l|r
    · have endL := (in_gap.mp l).2.1
      omega
    · have startR := (in_gap.mp r).1
      omega
  have sub : insert x (L∪R)⊆gaps A 1 H := by
    intro y hy
    rcases mem_insert.mp hy with e|lr
    · subst y; exact in_gap.mpr ⟨by dsimp [x]; omega,by omega,out⟩
    · rcases mem_union.mp lr with l|r
      · obtain ⟨lo,hi,h⟩ := in_gap.mp l
        exact in_gap.mpr ⟨lo,by omega,h⟩
      · obtain ⟨lo,hi,h⟩ := in_gap.mp r
        exact in_gap.mpr ⟨by omega,by omega,h⟩
  have total := card_le_card sub
  rw [card_insert_of_notMem outside,card_union_of_disjoint dis] at total
  change q ≤ (gaps A 1 H).card
  omega

theorem even_threshold {m q : ℕ} (hm : 1 < m) (hq : 1 < q)
    (units : ∀ d,0 < d → d < q → d.Coprime m) :
    r (m+1) (q*m+2) ≤ q*m+2-q := by
  classical
  apply capacity (by omega)
  intro A safe
  let L := gaps A 1 (m+1)
  let R := gaps A (m+2) (q*m+2)
  have left : 1 ≤ L.card := by simpa [L,Nat.add_comm] using
    (required (by omega : 0 < m) safe (r:=1) (fun d hd di => units d hd (by omega)) 1)
  have e := congrArg (·*m) (show q-1+1=q by omega)
  simp only [Nat.add_mul,Nat.one_mul] at e
  have right : q-1 ≤ R.card := by
    have z := required (by omega : 0 < m) safe (r:=q-1) (fun d hd di => units d hd (by omega)) (m+2)
    rwa [show m+2+(q-1)*m=q*m+2 by omega] at z
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro y yl yr
    have x := (in_gap.mp yl).2.1
    have z := (in_gap.mp yr).1
    omega
  have sub : L∪R⊆gaps A 1 (q*m+2) := by
    intro y h
    rcases mem_union.mp h with l|r
    · obtain ⟨lo,hi,out⟩ := in_gap.mp l
      exact in_gap.mpr ⟨lo,by omega,out⟩
    · obtain ⟨lo,hi,out⟩ := in_gap.mp r
      exact in_gap.mpr ⟨by omega,hi,out⟩
  have count := card_le_card sub
  rw [card_union_of_disjoint dis] at count
  omega

#print axioms odd_threshold
#print axioms even_threshold
end Erdos142FirstThreshold
