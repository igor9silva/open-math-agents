import JanelasEntreComprimentos
import CriterioPonderadoUniversal

/-! The small gaps between consecutive progression lengths are controlled,
simultaneously in every translate, by the weighted jump set of r_k.
Every decreasing nonnegative weight is allowed, including reciprocal weights. -/
namespace Erdos142AdjacentWeights
open Finset Erdos142Seven Erdos142MixedPlateau Erdos142Adjacent Erdos142TernaryAssembly
set_option maxHeartbeats 2600000

/-- Coordinate 1 denotes the first endpoint of the translated window. -/
def positions (P : ℕ → Prop) : Set ℕ := {x | P (x-1)}
def shortLengths (k M B : ℕ) : Set ℕ :=
  positions (fun i => r (k+1) (B+i)<r k (B+i)+M)
def shortColors (k M B a : ℕ) : Set ℕ :=
  positions (fun i => w₂ (k+1) (B+i+a)<w₂ k (B+i)+M)

theorem count_positions (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    count (positions P) n=((range n).filter P).card := by
  have eq : prefixSet (positions P) n=((range n).filter P).image Nat.succ := by
    ext x
    constructor
    · intro m;obtain ⟨⟨lo,hi⟩,yes⟩:=in_prefix.mp m
      exact mem_image.mpr ⟨x-1,mem_filter.mpr ⟨mem_range.mpr (by omega),yes⟩,by omega⟩
    · intro m;obtain ⟨y,inside,rfl⟩:=mem_image.mp m
      obtain ⟨yn,yes⟩:=mem_filter.mp inside
      exact in_prefix.mpr ⟨⟨by omega,by have:=mem_range.mp yn;omega⟩,by simpa [positions] using yes⟩
  rw [count,eq,card_image_of_injective _ Nat.succ_injective]

theorem multiple_cap (k n d : ℕ) : r k (d*n)≤d*r k n := by
  induction d with
  | zero => simpa using Erdos142ScaleLoss.interval_cap k 0
  | succ d ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (ProgressionProduct.maxCard_add_le k (d*n) n).trans (Nat.add_le_add_right ih _)

theorem counts {k M t : ℕ} (hk : 3≤k) (tail : M≤r (k+1) t) (B a n : ℕ) :
    count (shortLengths k M B) n ≤ (4*t*k)*count (jumps k) n ∧
    count (shortColors k M B a) n ≤ (4*t*k)*count (jumps k) n := by
  have left_ : count (shortLengths k M B) n=(gapWindow k M B n).card := count_positions _ n
  have right_ : count (shortColors k M B a) n=(mixedWindow k a M B n).card := count_positions _ n
  rw [left_,right_,count_jumps]
  by_cases zero : n=0
  · simp [zero,gapWindow,mixedWindow]
  have one : 1≤r k n := (ProgressionProduct.full_short (k:=k) (n:=1) (by omega) (by omega)).trans
    (ProgressionProduct.maxCard_monotone k (by omega))
  have scaled:=multiple_cap k n k
  have dominated:=Nat.le_mul_of_pos_left (r k n) (by omega : 0<k)
  have large : 1+r k n≤2*(k*r k n) := by omega
  have larger : 1+r k (k*n)≤2*(k*r k n) := by omega
  have ar : 2*t*(2*(k*r k n))=4*t*k*r k n := by ring
  exact ⟨(count_gap_window (by omega) tail B n).trans ((Nat.mul_le_mul_left (2*t) large).trans_eq ar),
    (count_mixed_window (by omega) tail B a n).trans ((Nat.mul_le_mul_left (2*t) larger).trans_eq ar)⟩

theorem from_count_to_weight {S A : Set ℕ} {C : ℕ} (bound : ∀ n,count S n≤C*count A n)
    {w : ℕ→ℝ} (pos : ∀ n,0≤w n) (down : Antitone w) (n : ℕ) :
    mass S w n≤(C:ℝ)*mass A w n := by
  have card (i : ℕ) : (count S i:ℝ)≤C*(count A i:ℝ) := by exact_mod_cast bound i
  rw [summation_by_parts,summation_by_parts A,mul_add,mul_sum]
  apply add_le_add
  · nlinarith only [mul_le_mul_of_nonneg_left (card n) (pos (n+1))]
  · apply sum_le_sum;intro i _
    nlinarith only [mul_le_mul_of_nonneg_left (card (i+1)) (sub_nonneg.mpr (down (show i+1 ≤ i+2 by omega)))]

theorem weighted_windows {k M t : ℕ} (hk : 3≤k) (tail : M≤r (k+1) t) {w : ℕ→ℝ}
    (pos : ∀ n,0≤w n) (down : Antitone w) (B a n : ℕ) :
    mass (shortLengths k M B) w n ≤ ((4*t*k:ℕ):ℝ)*mass (jumps k) w n ∧
    mass (shortColors k M B a) w n ≤ ((4*t*k:ℕ):ℝ)*mass (jumps k) w n :=
  ⟨from_count_to_weight (fun x => (counts hk tail B a x).1) pos down n,
    from_count_to_weight (fun x => (counts hk tail B a x).2) pos down n⟩

theorem weighted_series_bound {S A : Set ℕ} {C : ℝ} (nonneg : 0≤C) {w : ℕ→ℝ} (pos : ∀ n,0≤w n)
    (dom : ∀ n,mass S w n≤C*mass A w n) (sum : Summable (term A w)) :
    Summable (term S w) ∧ ∑' i,term S w i ≤ C*(∑' i,term A w i) := by
  have result:=series_comparison pos nonneg dom sum
  refine ⟨result,result.tsum_le_of_sum_range_le ?_⟩
  intro n
  rw [sum_term]
  apply (dom n).trans
  apply mul_le_mul_of_nonneg_left _ nonneg
  rw [←sum_term]
  exact sum.sum_le_tsum _ (fun i _ => term_nonneg pos i)

/-- A single finite constant works in every translated length interval,
in every translated color interval and for every number of extra colors. -/
theorem weighted_exceptional_series {k : ℕ} (hk : 3≤k) (M : ℕ) {w : ℕ→ℝ}
    (pos : ∀ n,0≤w n) (down : Antitone w)
    (input : ∀ S : Set ℕ,S.IsAPOfLengthFree k → Summable (term S w)) :
    ∃ C : ℝ,∀ B a : ℕ,
      (Summable (term (shortLengths k M B) w) ∧ ∑' i,term (shortLengths k M B) w i≤C) ∧
      (Summable (term (shortColors k M B a) w) ∧ ∑' i,term (shortColors k M B a) w i≤C) := by
  obtain ⟨A,_,safe,_,_,all_⟩:=series_test hk
  have sum:=((all_ w pos down).1).mp (input A safe)
  let t:=3^M
  have tail : M≤r (k+1) t := Nat.lt_two_pow_self.le.trans (ProgressionProduct.cantor_lower (by omega) M)
  refine ⟨((4*t*k:ℕ):ℝ)*(∑' i,term (jumps k) w i),fun B a => ?_⟩
  exact ⟨weighted_series_bound (by positivity) pos (fun n => (weighted_windows hk tail pos down B a n).1) sum,
    weighted_series_bound (by positivity) pos (fun n => (weighted_windows hk tail pos down B a n).2) sum⟩

#print axioms weighted_windows
#print axioms weighted_exceptional_series
end Erdos142AdjacentWeights
