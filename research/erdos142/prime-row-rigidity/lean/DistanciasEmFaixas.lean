import FaixaDeMultiplicadores

namespace Erdos142BandAssignment
open Finset Erdos142ColumnMatching Erdos142GroupedSteps Erdos142UnmatchedSteps
set_option maxHeartbeats 2200000

theorem distances {p Q h s E : ℕ} (prime : p.Prime) (Q1 : 0 < Q) (Qp : Q < p)
    (hp : h < p) (sp : s+2 ≤ p) (room : 2*h*Q ≤ p-1-s)
    (B : Finset ℕ) (fit : ∀ b∈B,0 < b ∧ b < p)
    (size : s+(groups p Q).card+E*Q < B.card) (mix : p^3 < (E+1)*s*h^2) :
    ∃ dist : ℕ → ℕ,(∀ b∈B,dist b ≤ (p-1-s)*(p-1) ∧ (b:ZMod p) = -(dist b:ZMod p)) ∧
      ∀ d,2 ≤ d → d < p → ∃ b∈B,∃ l,l ≤ p-1-s ∧ dist b=l*d := by
  classical
  obtain ⟨S,f,g,sub,injF,setF,injG,setG⟩ := assign prime Q1 Qp hp (by omega) B fit size mix
  let T := missed p Q S
  let a (u : ℕ) := if hu : u∈S then (setF u hu).2.choose else 0
  let z (d : ℕ) := if hd : d∈T then (setG d hd).2.choose else 0
  have ac {u : ℕ} (hu : u∈S) : 1 ≤ a u ∧ a u ≤ 2*h ∧ (f u:ZMod p) = -((a u:ZMod p)*Q*u) := by
    simpa only [a,dif_pos hu] using (setF u hu).2.choose_spec
  have zc {d : ℕ} (hd : d∈T) : 1 ≤ z d ∧ z d ≤ p-1-s ∧ (g d:ZMod p) = -((z d:ZMod p)*d) := by
    simpa only [z,dif_pos hd] using (setG d hd).2.choose_spec
  let fresh (b : ℕ) := ∃ u∈S,f u=b
  let extra (b : ℕ) := ∃ d∈T,g d=b
  let dist (b : ℕ) := if v : fresh b then a v.choose*Q*v.choose else
      if v : extra b then z v.choose*v.choose else p-b
  have groupAt {u : ℕ} (hu : u∈S) : dist (f u)=a u*Q*u := by
    have yes : fresh (f u) := ⟨u,hu,rfl⟩
    have eq : yes.choose=u := injF yes.choose_spec.1 hu yes.choose_spec.2
    simp only [dist,dif_pos yes,eq]
  have singleAt {d : ℕ} (hd : d∈T) : dist (g d)=z d*d := by
    have no : ¬fresh (g d) := by
      rintro ⟨u,hu,eq⟩
      exact (mem_sdiff.mp (setG d hd).1).2 (mem_image.mpr ⟨u,hu,eq⟩)
    have yes : extra (g d) := ⟨d,hd,rfl⟩
    have eq : yes.choose=d := injG yes.choose_spec.1 hd yes.choose_spec.2
    simp only [dist,dif_neg no,dif_pos yes,eq]
  refine ⟨dist,?_,?_⟩
  · intro b hb
    by_cases v : fresh b
    · obtain ⟨u,hu,rfl⟩ := v
      obtain ⟨d,hd,repr⟩ := mem_image.mp (sub hu)
      have dom := mem_Icc.mp hd
      have small := (representative_small (Q:=Q) dom.1 (show d < p by omega)).2
      rw [repr] at small
      have cap := (Nat.mul_le_mul_right Q (ac hu).2.1).trans room
      rw [groupAt hu]
      exact ⟨Nat.mul_le_mul cap (by omega),by simpa only [Nat.cast_mul] using (ac hu).2.2⟩
    by_cases e : extra b
    · obtain ⟨d,hd,rfl⟩ := e
      have dom := mem_Icc.mp (mem_filter.mp hd).1
      rw [singleAt hd]
      exact ⟨Nat.mul_le_mul (zc hd).2.1 dom.2,by simpa only [Nat.cast_mul] using (zc hd).2.2⟩
    rw [show dist b=p-b by simp only [dist,dif_neg v,dif_neg e]]
    obtain ⟨bl,bu⟩ := fit b hb
    have cap := Nat.le_mul_of_pos_left (p-1) (show 0 < p-1-s by omega)
    exact ⟨by omega,by rw [Nat.cast_sub bu.le,ZMod.natCast_self]; ring⟩
  · intro d d1 dp
    let u := rep d Q
    by_cases hu : u∈S
    · let l := a u*(Q/common d Q)
      have restore := Nat.div_mul_cancel (common_dvd d Q)
      have cap := (Nat.mul_le_mul (ac hu).2.1 (Nat.div_le_self Q (common d Q))).trans room
      refine ⟨f u,(setF u hu).1,l,cap,?_⟩
      rw [groupAt hu]
      calc
        a u*Q*u = a u*((Q/common d Q)*common d Q)*u := by rw [restore]
        _ = l*(u*common d Q) := by dsimp only [l]; ring
        _ = l*d := by rw [show u*common d Q=d from recovery]
    · have hd : d∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨d1,by omega⟩,hu⟩
      exact ⟨g d,(mem_sdiff.mp (setG d hd).1).1,z d,(zc hd).2.1,singleAt hd⟩

#print axioms distances
end Erdos142BandAssignment
