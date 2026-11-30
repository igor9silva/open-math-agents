import RotacoesCiclicas
import Mathlib.Data.List.Sort

/-! To compose interval digit bounds, put larger ratios of diameter to
radix minus one in the lower digit positions. This minimizes the endpoint
over every permutation for every input interval simultaneously. -/
namespace Erdos142RadixOrdering

structure Block where
  radix : ℕ
  diameter : ℕ
  count : ℕ
  growing : 1 < radix

def ratio (a : Block) : ℚ := (a.diameter : ℚ) / ((a.radix : ℚ) - 1)

/-- The first block describes the least significant digit. -/
def endpoint : List Block → ℕ → ℕ
  | [], x => x
  | a :: xs, x => a.radix * endpoint xs x + a.diameter

def ordered (xs : List Block) :=
  xs.mergeSort (fun a b => decide (ratio b ≤ ratio a))

private theorem adjacent (a b : Block) (x : ℕ) (h : ratio b ≤ ratio a) :
    a.radix*(b.radix*x+b.diameter)+a.diameter ≤
      b.radix*(a.radix*x+a.diameter)+b.diameter := by
  have pos (s : Block) : (0 : ℚ) < (s.radix : ℚ)-1 :=
    sub_pos.mpr (by exact_mod_cast s.growing)
  have cross := (div_le_div_iff₀ (pos b) (pos a)).mp h
  have step : (a.radix : ℚ)*(b.radix*x+b.diameter)+a.diameter ≤
      (b.radix : ℚ)*(a.radix*x+a.diameter)+b.diameter := by
    nlinarith only [cross]
  exact_mod_cast step

private theorem move_to_front (a : Block) (pre post : List Block) (x : ℕ)
    (before : ∀ b∈pre, ratio b ≤ ratio a) :
    endpoint (a :: (pre ++ post)) x ≤ endpoint (pre ++ a :: post) x := by
  induction pre with
  | nil => exact le_rfl
  | cons b tl ih =>
    have ab := adjacent a b (endpoint (tl++post) x) (before b (by simp))
    have tail := ih (fun c hc => before c (List.mem_cons_of_mem _ hc))
    exact ab.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b.radix tail) _)

theorem sorted_minimum (xs ys : List Block) (order : xs.Pairwise (fun a b => ratio b ≤ ratio a))
    (same : xs.Perm ys) (x : ℕ) : endpoint xs x ≤ endpoint ys x := by
  induction xs generalizing ys with
  | nil =>
    have empty_ : ys=[] := same.symm.eq_nil
    subst ys
    exact le_rfl
  | cons a tl ih =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (same.mem_iff.mp (List.mem_cons_self ..))
    have rest : tl.Perm (pre++post) := (List.perm_cons a).mp (same.trans List.perm_middle)
    have shorter := ih (pre++post) order.of_cons rest
    have left := Nat.add_le_add_right (Nat.mul_le_mul_left a.radix shorter) a.diameter
    apply left.trans
    apply move_to_front
    intro b hb
    exact List.rel_of_pairwise_cons order (rest.mem_iff.mpr (List.mem_append_left _ hb))

theorem best_order (xs ys : List Block) (same : xs.Perm ys) (x : ℕ) :
    endpoint (ordered xs) x ≤ endpoint ys x := by
  let cmp := fun a b => decide (ratio b ≤ ratio a)
  have tr (a b c : Block) (ab : cmp a b=true) (bc : cmp b c=true) : cmp a c=true := by
    simpa [cmp] using (le_trans (of_decide_eq_true bc) (of_decide_eq_true ab) : ratio c ≤ ratio a)
  have total_ (a b : Block) : (cmp a b || cmp b a)=true := by
    simpa [cmp] using (le_total (ratio b) (ratio a))
  have sorted := List.pairwise_mergeSort (le:=cmp) tr total_ xs
  apply sorted_minimum _ _ _ ((List.mergeSort_perm xs cmp).trans same) x
  simpa only [ordered,cmp,decide_eq_true_eq] using sorted

def Valid (r : ℕ → ℕ) (a : Block) : Prop :=
  ∀ x : ℕ, a.count*r (x+1) ≤ r (a.radix*x+a.diameter+1)

private theorem stack (r : ℕ → ℕ) (xs : List Block) (valid : ∀ a∈xs, Valid r a) (x : ℕ) :
    (xs.map Block.count).prod*r (x+1) ≤ r (endpoint xs x+1) := by
  induction xs with
  | nil => simp [endpoint]
  | cons a tl ih =>
    have tail := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb))
    have step := valid a (List.mem_cons_self ..) (endpoint tl x)
    simp only [List.map_cons,List.prod_cons,endpoint,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left a.count tail).trans step

theorem best_interval (r : ℕ → ℕ) (xs : List Block) (valid : ∀ a∈xs, Valid r a) (x : ℕ) :
    (xs.map Block.count).prod*r (x+1) ≤ r (endpoint (ordered xs) x+1) := by
  have same : (ordered xs).Perm xs := List.mergeSort_perm xs _
  have bound := stack r (ordered xs) (fun a ha => valid a (same.mem_iff.mp ha)) x
  rwa [(same.map Block.count).prod_eq] at bound

#print axioms best_order
#print axioms best_interval
end Erdos142RadixOrdering
