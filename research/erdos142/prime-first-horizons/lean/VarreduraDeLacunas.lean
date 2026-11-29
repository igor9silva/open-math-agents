import CoberturaPorAusencias

/-! A kernel-reducible exhaustive search over the missing sites of an interval.
The matrices of arithmetic progressions are indexed by their right endpoints. -/
namespace Erdos142HoleScan
open Finset Erdos142Seven Erdos142MissingSites
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

def edge : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, a, d => edge k a d ||| 2^(a+k*d)

theorem on_edge {k a d i : ℕ} (hi : i < k) : (edge k a d).testBit (a+i*d) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [edge,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    by_cases h : i=k
    · right; rw [h]
    · exact Or.inl (ih (by omega))

def demands (k x : ℕ) : List ℕ :=
  (List.range ((x-1)/(k-1))).map fun j => edge k (x-(k-1)*(j+1)) (j+1)

def rows (k x : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | s+1 => demands k x :: rows k (x+1) s

def search (k n : ℕ) : List (List ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | es::rest, x, last, t, mask =>
    decide ((n-last)/k ≤ t) &&
      ((es.all (fun e => (e &&& mask) != 0) && search k n rest (x+1) last t mask) ||
        (decide (0 < t) && search k n rest (x+1) x (t-1) (mask ||| 2^x)))

theorem tail_cost {k n : ℕ} (hk : 0 < k) {B : Finset ℕ} (meets : hits k n B) (x : ℕ) :
    (n-x)/k ≤ (B.filter (x < ·)).card := by
  classical
  by_cases endEarly : n ≤ x
  · simp [Nat.sub_eq_zero_of_le endEarly,Nat.zero_div]
  let q := (n-x)/k
  have cover (j : Fin q) : ∃ i < k, x+1+j.val*k+i ∈ B := by
    have bound := Nat.mul_le_mul_right k (show j.val+1 ≤ q from j.isLt)
    have max := Nat.div_mul_le_self (n-x) k
    change q*k ≤ n-x at max
    rw [Nat.succ_mul] at bound
    obtain ⟨i,hi,mem⟩ := meets (x+1+j.val*k,1) (by
      change 1 ≤ x+1+j.val*k ∧ 0 < 1 ∧ x+1+j.val*k+(k-1)*1 ≤ n
      simp only [Nat.mul_one]; omega)
    exact ⟨i,hi,by simpa only [sites,Nat.mul_one] using mem⟩
  choose off short present using cover
  let pick (j : Fin q) : {y // y ∈ B.filter (x < ·)} :=
    ⟨x+1+j.val*k+off j,mem_filter.mpr ⟨present j,by omega⟩⟩
  have mono : StrictMono pick := by
    intro j l jl
    have b := Nat.mul_le_mul_right k (show j.val+1 ≤ l.val from jl)
    rw [Nat.succ_mul] at b
    change x+1+j.val*k+off j < x+1+l.val*k+off l
    have small := short j
    omega
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective pick mono.injective

private theorem met_row {k n x : ℕ} (hk : 1 < k) (hx : 1 ≤ x) (xn : x ≤ n)
    {B : Finset ℕ} (meets : hits k n B) (e : ℕ) (where_ : e ∈ demands k x) :
    ∃ y, 0 < y ∧ y ≤ x ∧ y ∈ B ∧ e.testBit y = true := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp where_
  have s := List.mem_range.mp hj
  have bound := Nat.mul_le_mul_right (k-1) (show j+1 ≤ (x-1)/(k-1) from s)
  have mx := Nat.div_mul_le_self (x-1) (k-1)
  rw [Nat.mul_comm (j+1) (k-1)] at bound
  let a := x-(k-1)*(j+1)
  have al : 1 ≤ a := by dsimp [a]; omega
  have ax : a+(k-1)*(j+1)=x := by dsimp [a]; omega
  obtain ⟨i,hi,hit⟩ := meets (a,j+1) (show 1 ≤ a ∧ 0 < j+1 ∧ a+(k-1)*(j+1) ≤ n by omega)
  have early := Nat.mul_le_mul_right (j+1) (show i ≤ k-1 by omega)
  exact ⟨a+i*(j+1),by omega,by omega,hit,on_edge hi⟩

theorem follows {k n : ℕ} (hk : 1 < k) {B : Finset ℕ} (meets : hits k n B)
    (s x last t mask : ℕ) (start : 1 ≤ x) (lx : last < x) (finish : x+s ≤ n+1)
    (room : (B.filter (last < ·)).card ≤ t)
    (history : ∀ y < x,y ∈ B → 0 < y → mask.testBit y = true) :
    search k n (rows k x s) x last t mask = true := by
  induction s generalizing x last t mask with
  | zero => rfl
  | succ s ih =>
    simp only [rows,search,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
    refine ⟨(tail_cost (by omega) meets last).trans room,?_⟩
    by_cases present : x∈B
    · right
      have mx := mem_filter.mpr ⟨present,lx⟩
      have smaller : (B.filter (x < ·)).card < (B.filter (last < ·)).card := by
        apply card_lt_card
        rw [ssubset_iff_subset_ne]
        constructor
        · intro z hz
          obtain ⟨mem,l⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨mem,by omega⟩
        · intro eq
          have no : x ∉ B.filter (x < ·) := by simp
          exact no (eq ▸ mx)
      refine ⟨by omega,ih (x+1) x (t-1) (mask ||| 2^x) (by omega) (by omega) (by omega) (by omega) ?_⟩
      intro y hy mem pos
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      by_cases same : x=y
      · exact Or.inr same
      · exact Or.inl (history y (by omega) mem pos)
    · left
      refine ⟨List.all_eq_true.mpr ?_,ih (x+1) last t mask (by omega) (by omega) (by omega) room ?_⟩
      · intro e he
        obtain ⟨y,ypos,yl,yb,bit⟩ := met_row hk start (by omega) meets e he
        have ne : y≠x := fun eq => present (eq ▸ yb)
        have bm := history y (by omega) yb ypos
        simp only [bne_iff_ne]
        intro eq
        have atBit := congrArg (fun w : ℕ => w.testBit y) eq
        simp [Nat.testBit_and,bit,bm] at atBit
      · intro y hy mem pos
        have ne : y≠x := fun eq => present (eq ▸ mem)
        exact history y (by omega) mem pos

theorem upper_of_search {k n t : ℕ} (hk : 1 < k)
    (none : search k n (rows k 1 n) 1 0 t 0 = false) : r k n ≤ n-(t+1) := by
  apply upper hk
  intro B meets _
  by_contra! smaller
  have found := follows hk meets n 1 0 t 0 le_rfl (by decide) (by omega)
    ((card_le_card (filter_subset _ _)).trans (show B.card ≤ t by omega))
    (by intro y hy _ pos; omega)
  rw [none] at found
  contradiction
#print axioms upper_of_search
end Erdos142HoleScan
