import ArvoreDeRecipientes
import ParadaDeHipergrafos
import PotencialDeHipergrafos

/-! Theorem A of Campos and Samotij for uniform hypergraphs on finite sets
of natural numbers. Source: https://arxiv.org/html/2408.06617v2#S3 .
The cap on the fingerprint is exactly 8 r² p |V|. -/
namespace CamposSamotij
open Finset
set_option maxHeartbeats 2000000

private theorem construct {V : Edge} {r : ℕ} {p b M : ℝ}
    (hp : 0 ≤ p) (p₁ : p ≤ 1) (bp : 0 < b) (pb : p ≤ b) (m₀ : 0 ≤ M)
    (budget : 2*(r:ℝ)*b ≤ 1/2) (charge : M*(b/2)=(r:ℝ))
    (n : ℕ) : ∀ H : Graph, remaining V H=n → Base V r H → Controlled V r p b H →
      Fingerprinted V H p (M*(p*(V.card:ℝ)-weight p (low H r))) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H depth base control
    by_cases search : ∃ s L, Heavy V r p b H s L
    · obtain ⟨s,L,pivot⟩ := choose_pivot search
      let Y := links H s L
      let N : Graph := {L}
      have yesRep : Replacement H Y (s-L.card) := pivot.toHeavy.replace_accepted bp
      have noRep : Replacement H N L.card := pivot.toHeavy.replace_rejected bp
      have lp := pivot.pos
      have ls := pivot.short
      have sr := pivot.bounded
      have yp : 0 < s-L.card := by omega
      have yr : s-L.card < r := by omega
      have lr : L.card < r := by omega
      have left := ih (remaining V (update H Y)) ((remaining_decreases base yesRep).trans_eq depth)
        (update H Y) rfl (update_base base yesRep yp yr.le) (accepted_controlled hp bp.le control pivot)
      have right := ih (remaining V (update H N)) ((remaining_decreases base noRep).trans_eq depth)
        (update H N) rfl (update_base base noRep lp lr.le) (rejected_controlled hp p₁ pb control pivot)
      have plus := potential_increase base control yesRep yp yr hp bp.le budget
      have heavy : b ≤ weight p Y := by rw [show weight p Y=score p H s L from weight_links ..]; exact pivot.heavy
      have gain : weight p (low H r)+b/2 ≤ weight p (low (update H Y) r) := by linarith only [plus,heavy]
      have minus := potential_increase base control noRep lp lr hp bp.le budget
      have grow : weight p (low H r) ≤ weight p (low (update H N) r) := by
        linarith only [minus,weight_nonneg hp N]
      apply branch left right
      · have size : (L.card:ℝ) ≤ (r:ℝ) := by exact_mod_cast lr.le
        have scaled := mul_le_mul_of_nonneg_left gain m₀
        nlinarith only [size,charge,scaled]
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_left grow _) m₀
    · have cost := no_heavy_cost base hp bp.le (by linarith only [budget]) search
      apply leaf (filter_subset _ V : eligible V H ⊆ V)
        (fun _ inside free => independent_eligible inside free) (terminal_cheap base cost)
      exact mul_nonneg m₀ (sub_nonneg.mpr (terminal_total base hp cost))

/-- Campos--Samotij, Theorem A. All witnesses are finite. -/
theorem theorem_A {V : Edge} {H : Graph} {r : ℕ} {p : ℝ}
    (hr : 0 < r) (onV : On V H) (uniform : Uniform r H)
    (hp : 0 < p) (small : p ≤ 1/(8*(r:ℝ)^2)) :
    ContainerFamily V H p (8*(r:ℝ)^2*p*(V.card:ℝ)) := by
  let b : ℝ := 1/(4*(r:ℝ))
  let M : ℝ := 8*(r:ℝ)^2
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have r₁ : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have bp : 0 < b := by dsimp [b]; positivity
  have denom : 4*(r:ℝ) ≤ 8*(r:ℝ)^2 := by nlinarith only [sq_nonneg ((r:ℝ)-1),r₁]
  have pb : p ≤ b := small.trans ((div_le_div_iff₀ (by positivity : 0 < 8*(r:ℝ)^2)
    (by positivity : 0 < 4*(r:ℝ))).mpr (by simpa using denom))
  have p₁ : p ≤ 1 := pb.trans ((div_le_one (by positivity : 0 < 4*(r:ℝ))).mpr (by linarith))
  have budget : 2*(r:ℝ)*b ≤ 1/2 := by dsimp [b]; apply le_of_eq; field_simp <;> ring
  have charge : M*(b/2)=(r:ℝ) := by dsimp [M,b]; field_simp <;> ring
  have base : Base V r H := ⟨onV,fun E he => by rw [uniform E he]; exact ⟨hr,le_rfl⟩,uniform_sperner uniform⟩
  have out := construct (V:=V) (r:=r) hp.le p₁ bp pb (show 0 ≤ M by dsimp [M]; positivity)
    budget charge (remaining V H) H rfl base (uniform_controlled bp.le uniform)
  have empty : low H r=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro E he
    obtain ⟨hE,sz⟩ := mem_low.mp he
    rw [uniform E hE] at sz
    omega
  have simplify : M*(p*(V.card:ℝ)-weight p (low H r))=8*(r:ℝ)^2*p*(V.card:ℝ) := by
    simp [M,empty,weight,mul_assoc]
  rw [simplify] at out
  exact decode out

#print axioms theorem_A
end CamposSamotij
