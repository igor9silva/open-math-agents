import ExtensaoAposAPrimeiraGrade

/-! At prime lengths the first incompatible horizon is exactly the first
interval where the finite extremal number exceeds the size of the two-digit cube. -/
namespace Erdos142PrimePlateau
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrimeSquare Erdos142OddGrid
open Erdos142GreedyPrefix Erdos142FirstHorizon Erdos142FirstExtension
set_option maxHeartbeats 1700000

def start (p : ℕ) := (p-1)*p

private theorem census {p : ℕ} (hp : 1 < p) : (periodicSet p (start p)).card=(p-1)^2 := by
  rw [periodic_card,start,Nat.mul_div_left _ (by omega : 0 < p)]
  have split := congrArg ((p-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at split
  omega

private theorem dominates_until {p h : ℕ} (hp : 1 < p) (top : h < p^2) :
    Saturated p h (periodicSet p (start p)) := by
  intro x lo hi absent
  by_cases early : x ≤ start p
  · exact Erdos142OddGrid.covers (q:=p) hp x lo early absent
  let b := x-start p
  have limit := congrArg (·*p) (show p-1+1=p by omega)
  simp only [Nat.add_mul,Nat.one_mul,←pow_two] at limit
  change start p+p=p^2 at limit
  have b1 : 1 ≤ b := by dsimp [b]; omega
  have bp : b < p := by dsimp [b]; omega
  refine ⟨b,p,b1,by omega,by change b+start p=x; dsimp [b]; omega,?_⟩
  intro i short
  have bound := Nat.mul_le_mul_right p (show i+1 ≤ p-1 by omega)
  rw [Nat.succ_mul] at bound
  change i*p+p ≤ start p at bound
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  intro dvd
  have rem := Nat.mod_eq_zero_of_dvd dvd
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bp] at rem
  omega

theorem criterion {p h : ℕ} (prime : p.Prime) (hp : 3 ≤ p)
    (lo : start p ≤ h) (hi : h ≤ p^2) : firstFailure p ≤ h ↔ (p-1)^2 < r p h := by
  let G := periodicSet p (start p)
  have good := before_square_free prime
  have size : G.card=(p-1)^2 := census prime.one_lt
  constructor
  · intro failed
    by_contra! bound
    have perfect : ∀ n ≤ h,count (G:Set ℕ) n=r p n := by
      intro n nh
      by_cases before : n ≤ start p
      · exact (exact_until_square prime n before).1
      have eq : prefixSet (G:Set ℕ) n=G := by
        ext x
        exact ⟨fun hx => (in_prefix.mp hx).2,fun hx => by
          obtain ⟨low,high⟩ := mem_Icc.mp (mem_filter.mp hx).1
          exact in_prefix.mpr ⟨⟨low,by omega⟩,hx⟩⟩
      have upper : r p n ≤ r p h := ProgressionProduct.maxCard_monotone p nh
      have below := free_count_le good n
      change count (G:Set ℕ) n ≤ r p n at below
      rw [count,eq,size] at below ⊢
      omega
    exact (Nat.not_lt_of_ge failed) (before_failure hp good perfect)
  · intro beaten
    by_cases last : h=p^2
    · subst h; exact first_le hp (fun _ safe => Erdos142UniversalDefect.square_horizon hp safe)
    apply first_le hp
    intro A safe
    obtain ⟨n,hn,_,miss⟩ := small_deficit prime.one_lt good (dominates_until prime.one_lt (by omega))
      (show G.card < r p h by omega) safe
    exact ⟨n,hn,miss⟩

#print axioms criterion
end Erdos142PrimePlateau
