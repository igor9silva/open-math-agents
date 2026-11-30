import SecoesDePollard
import TransferenciaDeContagem

/-! Equation (2) of Jordan Pollard's 27 November 2026 preprint on
progression-free counting, with the sharper integer floor of log base two.
The theorem is unconditional and uses the actual interval extremal function. -/
namespace Erdos142PollardGrid
open Finset Real Erdos142Seven Erdos142CountingTransfer
open scoped BigOperators
set_option maxHeartbeats 2000000

private theorem bounded_cover {k : ℕ} (hk : 1 < k) {q : ℝ} (q₀ : 0 < q) (q₁ : q ≤ 1)
    {B : Finset ℕ} (h : Cheap k q B) :
    ∃ G : Finset (Finset ℕ), (∀ E ∈ G, E ⊆ B ∧ 2 ≤ E.card) ∧
      (∀ A ⊆ B, (A : Set ℕ).IsAPOfLength k → ∃ E ∈ G, E ⊆ A) ∧
      (G.card:ℝ)*q^(k-1) ≤ B.card := by
  classical
  obtain ⟨raw,edges,cover,cost⟩ := h
  let G := raw.filter (fun E => E.card ≤ k)
  have belongs (E : Finset ℕ) (hE : E ∈ G) : E ∈ raw := (mem_filter.mp hE).1
  refine ⟨G, fun E hE => edges E (belongs E hE), ?_, ?_⟩
  · intro A sub ha
    obtain ⟨E,hE,inc⟩ := cover A sub ha
    obtain ⟨a,d,card,_⟩ := ha
    change (A : Set ℕ).encard=(k:ℕ∞) at card
    rw [Set.encard_coe_eq_coe_finsetCard] at card
    have size : A.card=k := by exact_mod_cast card
    exact ⟨E,mem_filter.mpr ⟨hE,(card_le_card inc).trans_eq size⟩,inc⟩
  · have sum : (G.card:ℝ)*q^k ≤ q*(B.card:ℝ) := calc
      _ = ∑ _E ∈ G, q^k := by simp
      _ ≤ ∑ E ∈ G, q^E.card := sum_le_sum (fun E hE => pow_le_pow_of_le_one q₀.le q₁ (mem_filter.mp hE).2)
      _ ≤ ∑ E ∈ raw, q^E.card := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := cost
    have split : q^k=q^(k-1)*q := by conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    rw [split,←mul_assoc,mul_comm q (B.card:ℝ)] at sum
    exact (mul_le_mul_iff_left₀ q₀).mp sum

theorem grid_with_overlap {k n D m L : ℕ} (hk : 1 < k) (hn : 0 < n)
    (P : Finset ℕ) (has : P.Nonempty) (pr : ∀ p ∈ P, p.Prime) (small : ∀ p ∈ P, p ≤ D)
    (B : Finset ℕ) (insideB : B ⊆ Icc 1 n) {q : ℝ} (q₀ : 0 < q) (q₁ : q ≤ 1)
    (cheap : Cheap k q B)
    (overlap : ∀ {x y : ℕ}, x<y → y≤n → ((hits P D m x) ∩ (hits P D m y)).card ≤ m*L) :
    (m:ℝ)/((n:ℝ)+(D:ℝ)*m)*(B.card:ℝ)*
      (1-(L:ℝ)/((P.card:ℝ)*q^(k-1))) ≤ r k m := by
  obtain ⟨G,edges,cover,cost⟩ := bounded_cover hk q₀ q₁ cheap
  let z := (n:ℝ)+(D:ℝ)*m
  have zp : 0 < z := by dsimp [z]; positivity
  have pp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr has
  have hp : 0 < q^(k-1) := pow_pos q₀ _
  have bound : (B.card:ℝ)*((P.card:ℝ)*m) ≤ (P.card:ℝ)*z*(r k m:ℝ)+G.card*((m:ℝ)*(L:ℝ)) := by
    dsimp only [z]
    exact_mod_cast double_count_at hk B P pr small insideB G edges cover overlap
  have relax := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr cost)
    (show 0 ≤ (m:ℝ)*(L:ℝ) by positivity)
  change (m:ℝ)/z*(B.card:ℝ)*(1-(L:ℝ)/((P.card:ℝ)*q^(k-1))) ≤ _
  calc
    _ = ((B.card:ℝ)*((P.card:ℝ)*m)-(B.card:ℝ)/q^(k-1)*((m:ℝ)*(L:ℝ))) /
        ((P.card:ℝ)*z) := by field_simp <;> ring
    _ ≤ _ := (div_le_iff₀ (mul_pos pp zp)).mpr (by linarith only [bound,relax])

theorem grid_estimate {k n D m : ℕ} (hk : 1 < k) (hn : 0 < n)
    (P : Finset ℕ) (has : P.Nonempty) (pr : ∀ p ∈ P, p.Prime) (small : ∀ p ∈ P, p ≤ D)
    (B : Finset ℕ) (insideB : B ⊆ Icc 1 n) {q : ℝ} (q₀ : 0 < q) (q₁ : q ≤ 1)
    (cheap : Cheap k q B) :
    (m:ℝ)/((n:ℝ)+(D:ℝ)*m)*(B.card:ℝ)*
      (1-(Nat.log 2 n:ℝ)/((P.card:ℝ)*q^(k-1))) ≤ r k m :=
  grid_with_overlap hk hn P has pr small B insideB q₀ q₁ cheap (fun xy yn => pair pr small xy yn)

#print axioms grid_estimate
/-- Truncate a cheap hypergraph cover to sizes between two and k. -/
theorem bounded_cheap_cover {k : ℕ} (hk : 1<k) {q : ℝ} (hq : 0<q) (qu : q≤1)
    {B : Finset ℕ} (cheap : Cheap k q B) :
    ∃ G : Finset (Finset ℕ), (∀ E ∈ G, E ⊆ B ∧ 2 ≤ E.card) ∧
      (∀ A ⊆ B, (A : Set ℕ).IsAPOfLength k → ∃ E ∈ G, E ⊆ A) ∧
      (G.card:ℝ)*q^(k-1) ≤ B.card := bounded_cover hk hq qu cheap

end Erdos142PollardGrid
