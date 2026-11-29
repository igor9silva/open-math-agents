import CoberturaDisjuntaDasLinhas
import CustoDaJanelaDiagonal

/-! Split the full rows into equal consecutive blocks. A block with positive
surplus pays for itself once. Each remaining block is covered by its
diagonal window, whose cost is charged using disjoint selection. -/
namespace Erdos142RowCover
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2200000

theorem surplus_in_rows (p v k : ℕ) (H : Finset ℕ) :
    rowSurplus p v k H=∑ i∈rows (v,k),((rowHoles p i H).card-1) := by
  simp [rows,rowSurplus,sum_Ico_eq_sum_range]

theorem total_surplus {p N : ℕ} {H : Finset ℕ} (pp : 0 < p) (full : (p-1)*p ≤ N)
    (hit : hits p N H) :
    p-1+rowSurplus p 0 p H ≤ H.card := by
  have eq (k : ℕ) (hk : k ≤ p-1) :
      k+rowSurplus p 0 k H=(window p 0 k H).card := by
    induction k with
    | zero => simp [rowSurplus,window]
    | succ k ih =>
      have prev := ih (by omega)
      have pos := window_minimum (v:=k) (k:=1) pp hit ((Nat.mul_le_mul_right p hk).trans full)
      rw [window_append p 0 k 1]
      simp only [zero_add] at *
      change 1 ≤ (rowHoles p k H).card at pos
      unfold rowSurplus at prev ⊢
      simp only [sum_range_succ,zero_add] at *
      change _=(window p 0 k H).card+(rowHoles p k H).card;omega
  have base := eq (p-1) (by omega)
  have atEnd : p-1+1=p := by omega
  have whole := window_append p 0 (p-1) 1 H
  rw [atEnd] at whole
  simp only [zero_add] at whole
  have fee : rowSurplus p 0 p H=rowSurplus p 0 (p-1) H+((rowHoles p (p-1) H).card-1) := by
    unfold rowSurplus;conv_lhs => rw [←atEnd, sum_range_succ]
    simp only [zero_add,atEnd]
  rw [fee]
  have bound : (window p 0 p H).card ≤ H.card := card_le_card inter_subset_left
  change _= _ + (rowHoles p (p-1) H).card at whole
  omega

theorem block_transfer {R V T K : ℕ} (e : ℕ → ℕ) (tp : 0 < T) (extent : R ≤ V)
    (localWindow : ∀ i,i < R/T → (∑ r∈rows (i*T,T),e r)=0 →
       ∃ w : Interval,0 < w.2 ∧ rows w⊆range V ∧ rows (i*T,T)⊆rows w ∧ w.2 ≤ K*∑ r∈rows w,e r) :
    R ≤ ((∑ r∈range V,e r)+1)*T + 3*K*∑ r∈range V,e r := by
  classical
  let m:=R/T
  let block (i : ℕ) := rows (i*T,T)
  let C := (range m).filter (fun i => (∑ r∈block i,e r)=0)
  let D := range m \ C
  have cover (i : ℕ) (hi : i∈C) := localWindow i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  let w (i : ℕ) : Interval := if h : i∈C then (cover i h).choose else (0,0)
  have spec (i : ℕ) (hi : i∈C) : 0 < (w i).2 ∧ rows (w i)⊆range V ∧ block i⊆rows (w i) ∧
      (w i).2 ≤ K*∑ r∈rows (w i),e r := by simpa only [w,dif_pos hi,block] using (cover i hi).choose_spec
  let W := C.image w
  have pos (a : Interval) (ha : a∈W) : 0 < a.2 := by obtain ⟨i,hi,rfl⟩ := mem_image.mp ha;exact (spec i hi).1
  have box (a : Interval) (ha : a∈W) : rows a⊆range V := by obtain ⟨i,hi,rfl⟩ := mem_image.mp ha;exact (spec i hi).2.1
  have cost (a : Interval) (ha : a∈W) : a.2 ≤ K*∑ r∈rows a,e r := by obtain ⟨i,hi,rfl⟩ := mem_image.mp ha;exact (spec i hi).2.2.2
  have lim := charge_union W e V K pos box cost
  have apart (S : Finset ℕ) : (S:Set ℕ).PairwiseDisjoint block := by
    intro i hi k hk ne
    apply disjoint_left.mpr
    intro a ia ka
    have ii := mem_Ico.mp ia
    have kk := mem_Ico.mp ka
    change i * T ≤ a ∧ a < i * T + T at ii
    change k * T ≤ a ∧ a < k * T + T at kk
    rcases lt_or_gt_of_ne ne with less|more
    · have d := Nat.mul_le_mul_right T (show i+1 ≤ k by omega)
      rw [Nat.succ_mul] at d;omega
    · have d := Nat.mul_le_mul_right T (show k+1 ≤ i by omega)
      rw [Nat.succ_mul] at d;omega
  have incl : C.biUnion block⊆W.biUnion rows := by
    intro r hr;obtain ⟨i,hi,ri⟩ := mem_biUnion.mp hr
    exact mem_biUnion.mpr ⟨w i,mem_image_of_mem _ hi,(spec i hi).2.2.1 ri⟩
  have cleanSize := (card_le_card incl).trans lim
  rw [card_biUnion (apart C)] at cleanSize
  simp only [block,rows,Nat.card_Ico,Nat.add_sub_cancel_left,sum_const,nsmul_eq_mul] at cleanSize
  have paid (i : ℕ) (hi : i∈D) : 1 ≤ ∑ r∈block i,e r := by
    obtain ⟨im,notC⟩ := mem_sdiff.mp hi
    by_contra! zero
    exact notC (mem_filter.mpr ⟨im,by omega⟩)
  have dirtySize := sum_le_sum (s:=D) paid
  simp only [sum_const,nsmul_eq_mul,mul_one] at dirtySize
  rw [←sum_biUnion (apart D)] at dirtySize
  have inc : D.biUnion block⊆range V := by
    intro r hr;obtain ⟨i,hi,ri⟩ := mem_biUnion.mp hr
    have im := mem_range.mp (mem_sdiff.mp hi).1
    have cap := Nat.mul_le_mul_right T (show i+1 ≤ m by omega)
    rw [Nat.succ_mul] at cap
    have ends := Nat.div_mul_le_self R T
    have upper : r < i*T+T := (mem_Ico.mp ri).2
    exact mem_range.mpr (by dsimp only [m] at cap;omega)
  have dirty := dirtySize.trans (sum_le_sum_of_subset_of_nonneg (f:=e) inc (fun _ _ _ => Nat.zero_le _))
  have total := card_sdiff_add_card_eq_card (filter_subset (s:=range m) (fun i => (∑ r∈block i,e r)=0))
  change D.card+C.card=(range m).card at total
  rw [card_range] at total
  have mult := congrArg (·*T) total
  rw [Nat.add_mul] at mult
  have split_ := Nat.mod_add_div R T
  rw [Nat.mul_comm T] at split_
  have rest := Nat.mod_lt R tp
  have pay := Nat.mul_le_mul_right T dirty
  have paidBlocks : m*T ≤ (∑ r∈range V,e r)*T+3*K*∑ r∈range V,e r := by
    rw [←mult]
    exact Nat.add_le_add pay cleanSize
  rw [Nat.succ_mul]
  dsimp only [m] at paidBlocks;omega

#print axioms block_transfer
#print axioms total_surplus
end Erdos142RowCover
