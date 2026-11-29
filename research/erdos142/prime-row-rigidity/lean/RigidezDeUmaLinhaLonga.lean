import Mathlib

namespace Erdos142PrimeRigidity
set_option maxHeartbeats 2300000

structure Trace (p L : ℕ) (col : ℕ → ℕ) : Prop where
  bounded : ∀ i,i < L → 1 ≤ col i ∧ col i ≤ p
  decreasing : ∀ i v,i ≤ v → v < L → col v ≤ col i
  divisible : ∀ i d,0 < d → i+d < L → d ∣ col i-col (i+d)

theorem adjacent_small {p L t : ℕ} {col : ℕ → ℕ} (h : Trace p L col)
    (root : p ≤ t*t) (long : t+2 ≤ L) : ∃ u,u ≤ t ∧ col u-col (u+1) ≤ t := by
  by_contra! no
  have decline (v : ℕ) (hv : v ≤ t+1) : col v+v*(t+1) ≤ col 0 := by
    induction v with
    | zero => simp
    | succ v ih =>
      have drop := no v (by omega)
      have old := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have first := decline (t+1) le_rfl
  have cap := (h.bounded 0 (by omega)).2
  nlinarith only [first,cap,root,Nat.zero_le (col (t+1)),Nat.zero_le t]

theorem linear_tail {p L t u v : ℕ} {col : ℕ → ℕ} (h : Trace p L col) (root : p ≤ t*t)
    (cheap : col u-col (u+1) ≤ t) (far : u+2*t+2 ≤ v) (vL : v < L) :
    col v+(v-u)*(col u-col (u+1))=col u := by
  let d := v-u
  let q := col u-col (u+1)
  have dd : 2*t+2 ≤ d := by dsimp [d]; omega
  have A := h.divisible u d (by omega) (by dsimp [d]; omega)
  have B := h.divisible (u+1) (d-1) (by omega) (by dsimp [d]; omega)
  rw [show u+d=v by dsimp [d]; omega] at A
  rw [show u+1+(d-1)=v by dsimp [d]; omega] at B
  obtain ⟨a,ha⟩ := A
  obtain ⟨l,hl⟩ := B
  have bcap := (h.bounded (u+1) (by omega)).2
  have small : l ≤ t := by
    by_contra! large
    have bound := Nat.mul_le_mul (show t+1 ≤ d-1 by omega) (show t+1 ≤ l by omega)
    nlinarith only [bound,show (d-1)*l ≤ p from hl ▸ (Nat.sub_le _ _).trans bcap,root,Nat.zero_le t]
  have head := h.decreasing u (u+1) (by omega) (by omega)
  have tail := h.decreasing (u+1) v (by omega) vL
  have expand :=  congrArg (·*l) (show d-1+1=d by omega)
  simp only [Nat.add_mul,one_mul] at expand
  have exact_ : q+d*l=l+d*a := by dsimp only [q]; omega
  have res : q ≡ l [MOD d] := by
    change q%d=l%d
    have e := congrArg (·%d) exact_
    simpa [Nat.add_mod] using e
  have ql : q=l := res.eq_of_lt_of_lt (by dsimp [q]; omega) (by omega)
  have aa : l=a := Nat.eq_of_mul_eq_mul_left (show 0 < d by omega) (by omega)
  change col v+d*q=col u
  rw [ql,aa]; omega

theorem long_constant {p L t j : ℕ} {col : ℕ → ℕ} (h : Trace p L col)
    (root : p ≤ t*t) (long : 8*(t+j+1) ≤ L)
    (cap : ∀ a q,0 < q → q < p → a < L →
      (∀ v,a ≤ v → v < L → col v+(v-a)*q=col a) → L-a ≤ q+j-1) :
    ∀ i,i < L → col i=col 0 := by
  obtain ⟨u,ut,cheap⟩ := adjacent_small h root (by omega)
  let q := col u-col (u+1)
  let a := u+2*t+2
  have al : a < L := by dsimp [a]; omega
  have lines (v : ℕ) (av : a ≤ v) (vl : v < L) : col v+(v-u)*q=col u :=
    linear_tail h root cheap av vl
  have q0 : q=0 := by
    by_contra ne
    have small : q < p := by
      have l := (h.bounded (u+1) (by omega)).1
      have hmax := (h.bounded u (by omega)).2
      dsimp [q]; omega
    have budget := cap a q (by omega) small al (by
      intro v av vl
      have lv := lines v av vl
      have la := lines a le_rfl al
      have sub := congrArg (·*q) (show (v-a)+(a-u)=v-u by dsimp [a] at *; omega)
      simp only [Nat.add_mul] at sub; omega)
    change q ≤ t at cheap
    dsimp only [a] at budget; omega
  have constant (v : ℕ) (av : a ≤ v) (vl : v < L) : col v=col u := by simpa [q0] using lines v av vl
  have every (i : ℕ) (il : i < L) : col i=col u := by
    by_cases late : a ≤ i
    · exact constant i late il
    let n := L-2-i
    have sz : t+1 ≤ n := by dsimp [a] at late; dsimp [n]; omega
    have v1 : i+n=L-2 := by dsimp [n,a] at *; omega
    have v2 : i+(n+1)=L-1 := by omega
    have div1 := h.divisible i n (by omega) (by omega)
    have div2 := h.divisible i (n+1) (by omega) (by omega)
    rw [v1,constant (L-2) (by dsimp [a]; omega) (by omega)] at div1
    rw [v2,constant (L-1) (by dsimp [a]; omega) (by omega)] at div2
    have cop : n.Coprime (n+1) := by simp
    have big := cop.mul_dvd_of_dvd_of_dvd div1 div2
    have capi := (h.bounded i il).2
    have mono := h.decreasing i (L-1) (by omega) (by omega)
    rw [constant (L-1) (by dsimp [a]; omega) (by omega)] at mono
    by_contra ne
    have bounded := Nat.le_of_dvd (show 0 < col i-col u by omega) big
    have lower := Nat.mul_le_mul sz (show t+1 ≤ n+1 by omega)
    nlinarith only [lower,bounded,show col i-col u ≤ p from (Nat.sub_le _ _).trans capi,root,Nat.zero_le t]
  intro i il
  exact (every i il).trans (every 0 (by omega)).symm

#print axioms linear_tail
#print axioms long_constant
end Erdos142PrimeRigidity
