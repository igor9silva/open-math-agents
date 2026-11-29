import EnvelopeDosSaltos
import NitidezDaTestemunha

/-! The same witness simultaneously detects convergence for every decreasing
nonnegative weight. The sharpness assertion concerns this ternary assembly. -/
namespace Erdos142TernaryAssembly
open Finset Erdos142Seven
set_option maxHeartbeats 1900000

noncomputable def term (A : Set ℕ) (w : ℕ→ℝ) (i : ℕ) : ℝ := by
  classical exact if i+1∈A then w (i+1) else 0

theorem sum_term (A : Set ℕ) (w : ℕ→ℝ) (n : ℕ) : ∑ i∈range n,term A w i=mass A w n := by
  classical
  induction n with
  | zero => simp [mass,prefixSet]
  | succ n ih =>
    have fresh : n+1∉prefixSet A n := by intro h; have := (in_prefix.mp h).1.2; omega
    rw [sum_range_succ,ih]
    unfold mass
    rw [prefix_step A n]
    by_cases member : n+1∈A <;> simp [term,member,fresh,add_comm]

theorem term_nonneg {A : Set ℕ} {w : ℕ→ℝ} (hp : ∀ x,0 ≤ w x) (i : ℕ) : 0 ≤ term A w i := by
  classical unfold term
  split_ifs <;> simp [hp]

theorem series_comparison {A S : Set ℕ} {w : ℕ→ℝ} (hp : ∀ x,0 ≤ w x) {C : ℝ} (pos : 0 ≤ C)
    (dom : ∀ n,mass S w n ≤ C*mass A w n) (suma : Summable (term A w)) : Summable (term S w) := by
  apply summable_of_sum_range_le (c:=C*∑' i,term A w i) (term_nonneg hp)
  intro n
  rw [sum_term]
  apply (dom n).trans
  apply mul_le_mul_of_nonneg_left _ pos
  rw [←sum_term]
  exact suma.sum_le_tsum _ (fun i _ => term_nonneg hp i)

theorem series_test {k : ℕ} (hk : 3 ≤ k) : ∃ A : Set ℕ, A.Infinite ∧ A.IsAPOfLengthFree k ∧
    (∀ n,r k n ≤ 4*count A n) ∧
    (∀ c : ℝ, 0 ≤ c → c < 4 → ∀ J, ∃ j ≥ J,c*(count A (2*3^j):ℝ) < (r k (2*3^j):ℝ)) ∧
    ∀ w : ℕ→ℝ, (∀ x,0 ≤ w x) → Antitone w →
      (Summable (term A w) ↔ Summable (term (jumps k) w)) ∧
      (Summable (term A w) ↔ ∀ S : Set ℕ,S.IsAPOfLengthFree k → Summable (term S w)) := by
  obtain ⟨A,inf,safe,dom,gaps,masses⟩ := universal_envelope hk
  refine ⟨A,inf,safe,dom,?_,?_⟩
  · intro c cz ct J
    obtain ⟨j,hj,near⟩ := near_four hk cz ct J
    exact ⟨j,hj,by rwa [gaps]⟩
  · intro w hp hd
    have first : Summable (term A w) → Summable (term (jumps k) w) :=
      series_comparison hp (by norm_num : (0:ℝ) ≤ 4) (fun n => (masses w hp hd n).2)
    have second (S : Set ℕ) (hs : S.IsAPOfLengthFree k) :
        Summable (term (jumps k) w) → Summable (term S w) :=
      series_comparison hp (by norm_num : (0:ℝ) ≤ 1) (fun n => by simpa using (masses w hp hd n).1 S hs)
    exact ⟨⟨first,second A safe⟩,⟨fun h S hs => second S hs (first h),fun h => h A safe⟩⟩

#print axioms series_test
end Erdos142TernaryAssembly
