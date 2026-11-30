import DiferencasMistasEmDensidadeUm

/-! Uniform finite bounds on intervals with any left endpoint. The
exceptional consecutive-length gaps have upper Banach density zero. -/
namespace Erdos142Adjacent
open Finset Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2000000

noncomputable def gapWindow (k m B X : ℕ) :=
  (range X).filter (fun x => r (k+1) (B+x) < r k (B+x)+m)

noncomputable def mixedWindow (k a m B X : ℕ) :=
  (range X).filter (fun x => w₂ (k+1) ((B+x)+a) < w₂ k (B+x)+m)

private noncomputable def riseWindow (k B X : ℕ) :=
  (range X).filter (fun x => r k (B+x) < r k (B+x+1))

private theorem rise_count (k B X : ℕ) :
    (riseWindow k B X).card + r k B ≤ r k (B+X) := by
  induction X with
  | zero => simp [riseWindow]
  | succ X ih =>
    have mono : r k (B+X) ≤ r k (B+X+1) := ProgressionProduct.maxCard_monotone k (Nat.le_succ _)
    rw [show B+(X+1)=B+X+1 by omega]
    by_cases jump : r k (B+X) < r k (B+X+1)
    · have out : X∉riseWindow k B X := by simp [riseWindow]
      have inc : (riseWindow k B X).card+1+r k B ≤ r k (B+X+1) := by omega
      simpa only [riseWindow,range_add_one,filter_insert,if_pos jump,
        card_insert_of_notMem (show X∉((range X).filter (fun x => r k (B+x) < r k (B+x+1))) from out)] using inc
    · simpa only [riseWindow,range_add_one,filter_insert,if_neg jump] using ih.trans mono

private theorem some_increase {f : ℕ → ℕ} {s u : ℕ} (su : s ≤ u) (h : f s < f u) :
    ∃ i, s ≤ i ∧ i < u ∧ f i < f (i+1) := by
  induction u,su using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    by_cases inc : f s < f n
    · obtain ⟨i,l,r,h⟩ := ih inc
      exact ⟨i,l,by omega,h⟩
    · exact ⟨n,hn,by omega,by omega⟩

theorem count_gap_window {k m t : ℕ} (hk : 1 < k) (tail : m ≤ r (k+1) t) (B X : ℕ) :
    (gapWindow k m B X).card ≤ 2*t*(1+r k X) := by
  classical
  let J := riseWindow k B X
  let I (i : ℕ) := Ioc i (i+2*t)
  have cover : gapWindow k m B X ⊆ range (2*t) ∪ J.biUnion I := by
    intro x hx
    obtain ⟨domain,small⟩ := mem_filter.mp hx
    have xX := mem_range.mp domain
    by_cases early : x < 2*t
    · exact mem_union_left _ (mem_range.mpr early)
    have gain := append_tail hk (B+(x-2*t)) t
    rw [show B+(x-2*t)+2*t=B+x by omega] at gain
    obtain ⟨i,lo,hi,jump⟩ := some_increase (f:=fun i => r k (B+i)) (Nat.sub_le x (2*t))
      (by omega)
    have inside : i∈J := mem_filter.mpr ⟨mem_range.mpr (by omega),jump⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,inside,mem_Ioc.mpr ⟨hi,by omega⟩⟩)
  have total := (card_le_card cover).trans (card_union_le ..)
  have widths : (J.biUnion I).card ≤ J.card*(2*t) := by
    apply (card_biUnion_le (s:=J) (t:=I)).trans
    simp [I,Nat.card_Ioc]
  have sub : r k (B+X) ≤ r k B+r k X := ProgressionProduct.maxCard_add_le k B X
  have cap : J.card ≤ r k X := by have h:=rise_count k B X; change J.card+r k B ≤ _ at h; omega
  have cost := Nat.mul_le_mul_right (2*t) cap
  rw [card_range] at total
  nlinarith only [total,widths,cost]

/-- Subadditivity of the mixed thresholds controls the length of the
image of each color interval, regardless of where the interval starts. -/
theorem mixed_subadd {k : ℕ} (hk : 1 < k) (c d : ℕ) : w₂ k (c+d) ≤ w₂ k c+w₂ k d := by
  let n := w₂ k c
  let t := w₂ k d
  have sub : r k (n+t) ≤ r k n+r k t := ProgressionProduct.maxCard_add_le k n t
  have ac : n=c+r k n := length_color_size hk c
  have ad : t=d+r k t := length_color_size hk d
  apply (threshold hk).mpr
  change c+d ≤ n+t-r k (n+t)
  omega

/-- Shift each color to its first forcing length. Subadditivity limits the
image interval to the first forcing length for X colors. -/
theorem mixed_le_gap {k m : ℕ} (hk : 1 < k) (B a X : ℕ) :
    (mixedWindow k a m B X).card ≤ (gapWindow k m (w₂ k B) (w₂ k X)).card := by
  classical
  let V:=mixedWindow k a m B X
  let n:=w₂ k B
  let f (x : ℕ) := w₂ k (B+x)-n
  have back (x : ℕ) : n+f x=w₂ k (B+x) := by
    have h := color_mono hk (Nat.le_add_right B x)
    change n ≤ w₂ k (B+x) at h
    exact Nat.add_sub_of_le h
  have inj : Function.Injective f := by
    intro x y e
    have c := different_colors hk (show w₂ k (B+x)=w₂ k (B+y) by rw [←back x,←back y,e])
    omega
  have cover : V.image f ⊆ gapWindow k m n (w₂ k X) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨domain,small⟩:=mem_filter.mp hx
    have width := mixed_subadd hk B x
    have cx := mem_range.mp domain
    have lt := (color_mono hk cx.le).lt_of_ne (fun e => cx.ne (different_colors hk e))
    have side := back x
    have cmp:=adjacent_comparison hk (B+x)
    have mono:=color_mono (k:=k+1) (by omega) (Nat.le_add_right (B+x) a)
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      change w₂ k (B+x) ≤ n+w₂ k x at width
      omega
    · rw [side]
      omega
  have count := card_le_card cover
  rwa [card_image_of_injective _ inj] at count

theorem count_mixed_window {k m t : ℕ} (hk : 1 < k) (tail : m ≤ r (k+1) t) (B a X : ℕ) :
    (mixedWindow k a m B X).card ≤ 2*t*(1+r k (k*X)) := by
  have short := (mixed_le_gap (m:=m) hk B a X).trans (count_gap_window hk tail _ _)
  have mono : r k (w₂ k X) ≤ r k (k*X) := ProgressionProduct.maxCard_monotone k (length_color_cap hk X)
  exact short.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left mono 1))

#print axioms count_gap_window
#print axioms mixed_subadd
#print axioms count_mixed_window
end Erdos142Adjacent
