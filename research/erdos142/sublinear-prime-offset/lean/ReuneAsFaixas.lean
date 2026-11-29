import CentroEmUmaFaixa

namespace Erdos142ManyCenters
open Finset Erdos142BandAssignment Erdos142GroupedSteps Erdos142Seven
set_option maxHeartbeats 2600000

theorem assemble {p k j s m : ℕ} (pk : p ≤ k) (jp : j < p) (ms : m ≤ s)
    (sp : s+2 ≤ p) (sp0 : 0 < s) (area : m*(8*s) ≤ j)
    (localData : ∀ v,v < m → Nonempty (LocalSites p k j (k-1-v) (v*(8*s)) s)) :
    Nonempty (Placement p k m j) := by
  classical
  let W := 8*s
  have wp : 0 < W := by dsimp [W]; omega
  let which (b : ℕ) := (b-1)/W
  let site (b : ℕ) := if hv : which b < m then (localData (which b) hv).some.site b else (k-1)*p+b
  have own {v b : ℕ} (lo : v*W < b) (hi : b ≤ v*W+W) : which b=v := by
    apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.succ_mul]; omega
  have belongs (b : ℕ) (bl : 1 ≤ b) : which b*W < b ∧ b ≤ which b*W+W := by
    have ar := Nat.mod_add_div (b-1) W
    rw [mul_comm W] at ar
    have rem := Nat.mod_lt (b-1) wp
    dsimp only [which]; omega
  refine ⟨⟨site,?_,?_⟩⟩
  · intro b bl bj
    by_cases hv : which b < m
    · simp only [site,dif_pos hv]
      exact (localData (which b) hv).some.fit b (belongs b bl).1 (belongs b bl).2
    · simp only [site,dif_neg hv]
      unfold top
      exact ⟨by omega,by omega,after_col _ (by omega)⟩
  · intro c cl cu a d i al dl dp ik end_ cross
    let v := k-1-c
    have vm : v < m := by dsimp [v]; omega
    have center : k-1-v=c := by dsimp [v]; omega
    obtain ⟨t,tk,b,bl,bu,hit⟩ := (localData v vm).some.block a d i al dl dp ik end_ (by rwa [center])
    have eq : which b=v := own bl bu
    refine ⟨t,tk,b,by omega,?_,?_⟩
    · have bound := Nat.mul_le_mul_right W (show v+1 ≤ m by omega)
      rw [Nat.succ_mul] at bound
      change m*W ≤ j at area
      change b ≤ v*W+W at bu
      omega
    · have same (z : ℕ) (hz : z < m) (e : which b=z) : site b=(localData z hz).some.site b := by
        subst z
        simp only [site,dif_pos hz]
      rw [same _ vm eq]
      exact hit

theorem finite_gain {p k j s m D Q h E : ℕ} (prime : p.Prime) (pk : p ≤ k)
    (jp : j < p) (ms : m ≤ s) (sp : s+2 ≤ p) (wide : D.factorial ≤ s)
    (area : m*(8*s) ≤ j) (smallSteps : 1 ≤ D) (forward : m*p ≤ s*(D+1))
    (Q1 : 0 < Q) (Qp : Q < p) (hp : h < p) (room : 2*h*Q ≤ p-1-s)
    (size : s+(groups p Q).card+E*Q < 4*s) (mix : p^3 < (E+1)*s*h^2) :
    (k-1)*(p-1)+m ≤ r k (top p k j) := by
  classical
  have s1 := (Nat.factorial_pos _).trans_le wide
  have localD (v : ℕ) (vm : v < m) : Nonempty (LocalSites p k j (k-1-v) (v*(8*s)) s) := by
    let left := v*(8*s)
    let c := k-1-v
    have cols : left+8*s ≤ j := by
      have z := Nat.mul_le_mul_right (8*s) (show v+1 ≤ m by omega)
      rw [Nat.succ_mul] at z
      exact z.trans area
    have Bsize : (band left s).card=4*s := by simp only [band,Nat.card_Icc]; omega
    obtain ⟨dist,fits,all⟩ := distances prime Q1 Qp hp sp room (band left s)
      (fun b hb => by obtain ⟨lo,hi⟩ := mem_Icc.mp hb; omega) (by rwa [Bsize]) mix
    apply local_exists (c:=c) pk jp (by dsimp [c]; omega) (Nat.sub_le _ _) wide cols _ dist fits all smallSteps
    have ar := congrArg (·*p) (Nat.sub_add_cancel (show v ≤ k-1 by omega))
    simp only [Nat.add_mul] at ar
    have first := Nat.mul_le_mul_right p (show v+1 ≤ m by omega)
    rw [Nat.succ_mul] at first
    dsimp only [top,c]
    omega
  exact improves prime pk jp (by omega) (assemble pk jp ms sp s1 area localD).some

#print axioms finite_gain
end Erdos142ManyCenters
