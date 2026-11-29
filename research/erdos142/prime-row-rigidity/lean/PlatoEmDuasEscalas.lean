import DuasEscalasDeLinhas
import ColunaForcadaNaJanela
import PlatoPelaPrimeiraPosicao

/-! First choose a window with little surplus, then choose a clean
subwindow inside it. The local cost of a column change and the global
cost of a whole column exclude the same hitting set at two scales. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142DomainProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem two_scale_plateau {p j m s A : ℕ} (prime : p.Prime) (hj : 1 ≤ j) (jp : j ≤ p)
    (ms : j ≤ m*s) (space : m*(s*A) ≤ p-1)
    (long : 8*(p.sqrt+j+2) ≤ A)
    (localCost : bits p+(2*bits p+1)*s < A)
    (globalCost : bits p+(2*bits p+1)*j < s*A) :
    r p (p*(p-1)+j)=(p-1)^2 := by
  apply plateau_of_no_transversal prime
  intro H fit hit budget
  let R := p-1
  let N := R*p+j
  let K := s*A
  have mpos : 0 < m := by by_contra! h;simp [show m=0 by omega] at ms;omega
  have spos : 0 < s := by by_contra! h;simp [show s=0 by omega] at ms;omega
  have a1 : 0 < A := by omega
  have ak : A ≤ K := Nat.le_mul_of_pos_left A spos
  have kr : K ≤ R := (Nat.le_mul_of_pos_left K mpos).trans space
  have rp : R < p := Nat.sub_lt prime.pos (by decide)
  have room : (0+R)*p ≤ N := by simp [N]
  have num : (window p 0 R H).card < R+m*s := by
    have lim : (window p 0 R H).card ≤ H.card := card_le_card inter_subset_left
    dsimp only [R] at *;omega
  obtain ⟨i,im,outerCost⟩ := cheap_window prime.pos hit room space num
  let v := i*K
  change (window p (0+v) K H).card < K+s at outerCost
  rw [Nat.zero_add] at outerCost
  have vR : v+K ≤ R := by
    have w := (Nat.mul_le_mul_right K (show i+1 ≤ m by omega)).trans space
    rwa [Nat.succ_mul] at w
  have macroRoom := (Nat.mul_le_mul_right p vR).trans (Nat.le_add_right (R*p) j)
  have microNum : (window p v K H).card < K+s*1 := by simpa using outerCost
  obtain ⟨b,bs,micro⟩ := cheap_window prime.pos hit macroRoom (le_rfl : s*A ≤ K) microNum
  let u := v+b*A
  change (window p u A H).card < A+1 at micro
  have last_ : u+A ≤ v+K := by
    have le := Nat.mul_le_mul_right A (show b+1 ≤ s by omega)
    rw [Nat.succ_mul] at le
    change b*A+A ≤ K at le;dsimp only [u];omega
  have smallRoom := (Nat.mul_le_mul_right p last_).trans macroRoom
  have ones := exactly_one_rows (u:=u) (A:=A) prime.pos hit smallRoom (by omega)
  have base : p*(p-1) ≤ (p-1)*p+j := by rw [mul_comm p];omega
  obtain ⟨c,c1,cp,band⟩ := actual_long_column prime.pos smallRoom base hit budget
    (Nat.lt_succ_sqrt p).le (by omega) ones
  have no : ¬StepCover p A s := fun cov => localCost.not_ge (step_cover_bits prime.pos (ak.trans_lt (kr.trans_lt rp)) cov)
  have fill := force_window prime a1 (ak.trans_lt (kr.trans_lt rp)) spos macroRoom
    (Nat.le_add_right v (b*A)) last_ c1 cp hit (by omega) band no
  have full := band_step_cover prime hj jp (a1.trans_le ak) (kr.trans_lt rp) vR c1 cp hit budget fill
  exact globalCost.not_ge (step_cover_bits prime.pos (kr.trans_lt rp) full)

#print axioms two_scale_plateau
end Erdos142PrimeRigidity
