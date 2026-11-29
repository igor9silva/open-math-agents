import IncidenciasDaGradeModular
import CoberturaDePollard

/-! The finite modular-grid estimate in the appendix of Pollard and Codex.
The prime field eliminates the ambient logarithm in the pair incidence
at the cost of embedding [n] in a field of size larger than 2n. -/
namespace Erdos142ModularSampling
open Finset Real Erdos142Seven Erdos142AffineMoments Erdos142PollardGrid Erdos142CountingTransfer
set_option maxHeartbeats 2200000
variable {P : ℕ} [Fact P.Prime]

theorem sum_active {n m : ℕ} (hm : m<P) (room : 2*n<P) (B : Finset ℕ) (inside : B⊆Icc 1 n)
    (G : Finset (Finset ℕ)) (edges : ∀ E∈G, E⊆B ∧ 2≤E.card) :
    total (fun z : K P×K P => ((active G (slice B m z)).card:ℤ)) ≤ (G.card:ℤ)*(m*(m-1):ℤ) := by
  classical
  let hit := fun E : Finset ℕ => fun z : K P×K P => if E⊆slice B m z then (1:ℤ) else 0
  have point (z : K P×K P) : ((active G (slice B m z)).card:ℤ)=∑ E∈G,hit E z := by
    simp [active,hit]
  rw [funext point,total_sum]
  have bound (E : Finset ℕ) (he : E∈G) : total (hit E) ≤ (m:ℤ)*(m-1) := by
    obtain ⟨sub,two⟩ := edges E he
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
    have xn := (mem_Icc.mp (inside (sub hx))).2
    have yn := (mem_Icc.mp (inside (sub hy))).2
    rw [← pair_total (P:=P) hm (by omega : x<P) (by omega : y<P) ne]
    apply total_mono
    intro u v _
    by_cases present : E⊆slice B m (u,v)
    · have a := (mem_filter.mp (present hx)).2
      have b := (mem_filter.mp (present hy)).2
      simp only [hit,if_pos present,mark,if_pos a,if_pos b,mul_one,le_refl]
    · simp only [hit,if_neg present]
      dsimp [mark]
      split <;> split <;> decide
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

theorem modular_double_count {k n m : ℕ} (hk : 1<k) (hm : m<P) (room : 2*n<P)
    (B : Finset ℕ) (inside : B⊆Icc 1 n) (G : Finset (Finset ℕ))
    (edges : ∀ E∈G, E⊆B ∧ 2≤E.card)
    (cover : ∀ A⊆B, (A:Set ℕ).IsAPOfLength k → ∃ E∈G,E⊆A) :
    (B.card:ℤ)*((P:ℤ)-1)*m ≤ (P:ℤ)*(P-1:ℤ)*(r k m:ℤ)+(G.card:ℤ)*(m*(m-1):ℤ) := by
  have localBound (u v : K P) (nz : u≠0) :
      ((slice B m (u,v)).card:ℤ) ≤ (r k m:ℤ)+((active G (slice B m (u,v))).card:ℤ) := by
    obtain ⟨C,sub,free,removed⟩ := delete_cover (G:=G) (filter_subset _ B : slice B m (u,v)⊆B)
      (fun E he => card_pos.mp (by have := (edges E he).2; omega)) cover
    exact_mod_cast removed.trans (Nat.add_le_add_right (modular_projection hk room inside nz sub free) _)
  have inequality := total_mono (a:=fun z : K P×K P => ((slice B m z).card:ℤ))
    (b:=fun z => (r k m:ℤ)+((active G (slice B m z)).card:ℤ)) localBound
  rw [sum_slice hm,total_add,total_const,ZMod.card] at inequality
  exact inequality.trans (add_le_add le_rfl (sum_active hm room B inside G edges))

theorem grid_estimate {k n m : ℕ} (hk : 1<k) (mp : 0 < m) (hm : m<P) (room : 2*n<P)
    {B : Finset ℕ} (inside : B⊆Icc 1 n) {p : ℝ} (pp : 0<p) (pu : p≤1) (cheap : Cheap k p B) :
    (m:ℝ)/(P:ℝ)*(B.card:ℝ)*(1-((m:ℝ)-1)/(((P:ℝ)-1)*p^(k-1))) ≤ r k m := by
  obtain ⟨G,edges,cover,cost⟩ := bounded_cheap_cover hk pp pu cheap
  have zp : 0<(P:ℝ) := by exact_mod_cast (show 0<P by omega)
  have q : 0<(P:ℝ)-1 := by
    have h : (1:ℝ)<P := by exact_mod_cast (show 1<P by omega)
    linarith
  have powp := pow_pos pp (k-1)
  have raw : (B.card:ℝ)*((P:ℝ)-1)*m ≤ (P:ℝ)*((P:ℝ)-1)*(r k m:ℝ)+(G.card:ℝ)*((m:ℝ)*(m-1)) := by
    exact_mod_cast modular_double_count hk hm room B inside G edges cover
  have m₁ : (1:ℝ) ≤ m := by exact_mod_cast mp
  have price := mul_le_mul_of_nonneg_right ((le_div_iff₀ powp).mpr cost)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr m₁))
  have id : (m:ℝ)/P*(B.card:ℝ)*(1-((m:ℝ)-1)/(((P:ℝ)-1)*p^(k-1))) =
      ((B.card:ℝ)*((P:ℝ)-1)*m-(B.card:ℝ)/p^(k-1)*((m:ℝ)*(m-1)))/((P:ℝ)*((P:ℝ)-1)) := by
    field_simp [zp.ne',q.ne',powp.ne']
  rw [id]
  apply (div_le_iff₀ (mul_pos zp q)).mpr
  linarith only [raw,price]

#print axioms modular_double_count
#print axioms grid_estimate
end Erdos142ModularSampling
