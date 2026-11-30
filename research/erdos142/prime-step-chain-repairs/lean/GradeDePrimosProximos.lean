import ContagemDeResiduosNasBordas

/-! Exact finite form of the nearby-prime obstruction. The exceptional
modulus b must be prime. The longer progression length need not be prime. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2400000

theorem nearby_grid {b h : ℕ} (prime : b.Prime) (small : (h+1)^2+2<b) :
    let g:=h+1
    let p:=b+g
    let t:=h*b+(g^2+2)
    let N:=p*b+t
    let H:=grid b N (b-1)
    N=p*(p-1)+g+2 ∧ H.card=p+g-1 ∧
    IsLeast {n : ℕ | ∃ J : Finset ℕ,Disjoint H J ∧ J⊆range N ∧ J.card=n ∧ HitsAll p N (H∪J)} (b-1) ∧
    (∀ J : Finset ℕ,J∈gridRepairs p b t (b-1) ↔ J.card=b-1 ∧ HitsAll p N (H∪J)) ∧
    (gridRepairs p b t (b-1)).card=b^(g^2+2)*(b+1)^(b-1-(g^2+2)) ∧
    (∀ H' : Finset ℕ,HitsStep p b N H' → H'.card≤p+g →
      2*(b-1)≤(H' \ H).card+(H \ H').card+1) := by
  dsimp only
  let p:=b+(h+1)
  let t:=h*b+((h+1)^2+2)
  let N:=p*b+t
  have bp : b≤p := by dsimp [p];omega
  have below : p<2*b := by dsimp [p];nlinarith only [small,Nat.zero_le (h*h)]
  have pred : p-1=b+h := by dsimp [p]
  have hr : b-1<b := by have := prime.pos;omega
  have gridN : N=p*(p-1)+(h+1)+2 := by dsimp [N,t];rw [pred];dsimp [p];ring
  have qN : N=(b+2*h+1)*b+((h+1)^2+2) := by dsimp [N,t,p];ring
  have width : t+b≤p*b := by
    dsimp [t,p]
    nlinarith [small,prime.two_le,Nat.mul_self_le_mul_self (show 2≤b from prime.two_le)]
  have maxStep : N≤(p-1)*(p+1) := by
    rw [gridN,pred];dsimp [p];nlinarith [prime.two_le]
  have count : (grid b N (b-1)).card=p+(h+1)-1 := by
    rw [qN,grid_card hr small,if_neg (by omega : ¬b-1<(h+1)^2+2)]
    dsimp [p];omega
  refine ⟨gridN,count,sharp_grid_all_steps prime bp below hr width maxStep,
    fun J => grid_repairs_iff prime bp below hr width maxStep J,?_,?_⟩
  · exact nearby_prime_count (b:=b) (g:=h+1) (by omega) small
  · intro A hits budget
    have hp:=prime.pos.trans_le bp
    have haveRoom : t≤p*b := by omega
    have eq := grid_defects hp hr width
    have number : (defects p b t (grid b N (b-1))).card=b-1 := by
      rw [show N=p*b+t by rfl,eq,card_erase_of_mem (mem_range.mpr hr),card_range]
    have cost := edit_obstruction (H:=grid b N (b-1)) (s:=1) hp prime.pos haveRoom hits
      (by change A.card≤(grid b N (b-1)).card+1;rw [count];dsimp [p] at *;omega)
    rwa [number] at cost

#print axioms nearby_grid
end Erdos142StepFringes
