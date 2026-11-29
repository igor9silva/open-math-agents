import EscolhaDaJanela
import PrimeiraPosicaoLivre

/-! With two marked rows, any long enough interval contains a K-row
window meeting at most one mark and containing A consecutive unmarked rows. -/
namespace Erdos142DomainProof
open Finset Erdos142PrimeRigidity
set_option maxHeartbeats 2000000

theorem two_mark_window {p K A a b : ℕ} (ab : a≤b) (br : b≤p-1)
    (ak : A≤K) (twice : 2*K≤p-1) (thrice : 3*A≤p-1) : ∃ v u,GoodWindow p K A a b v u := by
  by_cases late : K≤a
  · exact ⟨0,0,by dsimp [GoodWindow];omega⟩
  by_cases early : b<K
  · exact ⟨K,K,by dsimp [GoodWindow];omega⟩
  have fee : ({a,b}:Finset ℕ).card<3 := by
    have le := card_insert_le a ({b}:Finset ℕ);simp only [card_singleton] at le;omega
  obtain ⟨u,in_,pure⟩ := clean_block fee thrice
  have away (z : ℕ) (mark : z∈({a,b}:Finset ℕ)) : z<u ∨ u+A≤z := by
    by_contra! inside
    have n := pure (z-u) (by omega)
    exact n (by rwa [show u+(z-u)=z by omega])
  have na := away a (by simp)
  have nb := away b (by simp)
  by_cases left_ : u+A≤b
  · exact ⟨min u (b-K),u,by dsimp [GoodWindow];omega⟩
  · exact ⟨min u (p-1-K),u,by dsimp [GoodWindow];omega⟩

#print axioms two_mark_window
end Erdos142DomainProof
