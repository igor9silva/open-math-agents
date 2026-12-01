import CortesPrimo17Linhas0e8
import CortesPrimo17Linhas1e8
import CortesPrimo17Linhas1e9
import CortesPrimo17Linhas2e8
import CortesPrimo17Linhas2e9
import CortesPrimo17Linhas2e10
import CortesPrimo17Linhas3e8
import CortesPrimo17Linhas3e9
import CortesPrimo17Linhas3e10
import CortesPrimo17Linhas3e11
import CortesPrimo17Linhas4e8
import CortesPrimo17Linhas4e9
import CortesPrimo17Linhas4e10
import CortesPrimo17Linhas4e11
import CortesPrimo17Linhas4e12
import CortesPrimo17Linhas5e5
import CortesPrimo17Linhas5e6
import CortesPrimo17Linhas5e7
import CortesPrimo17Linhas5e8
import CortesPrimo17Linhas5e9
import CortesPrimo17Linhas5e10
import CortesPrimo17Linhas5e11
import CortesPrimo17Linhas5e12
import CortesPrimo17Linhas5e13
import CortesPrimo17Linhas6e6
import CortesPrimo17Linhas6e7
import CortesPrimo17Linhas6e8
import CortesPrimo17Linhas6e9
import CortesPrimo17Linhas6e10
import CortesPrimo17Linhas6e11
import CortesPrimo17Linhas6e12
import CortesPrimo17Linhas6e13
import CortesPrimo17Linhas6e14
import CortesPrimo17Linhas7e7
import CortesPrimo17Linhas7e8
import CortesPrimo17Linhas7e9
import CortesPrimo17Linhas7e10
import CortesPrimo17Linhas7e11
import CortesPrimo17Linhas7e12
import CortesPrimo17Linhas7e13
import CortesPrimo17Linhas7e14
import CortesPrimo17Linhas7e15
import CortesPrimo17Linhas8e8
import CortesPrimo17Linhas8e9
import CortesPrimo17Linhas8e10
import CortesPrimo17Linhas9e9
import CortesPrimo17Linhas9e10
import CortesPrimo17Linhas10e10
import EscolhaDaJanela

namespace Erdos142DomainProof.W17Lotes
set_option maxHeartbeats 0
set_option maxRecDepth 10000
private def windows : List (ℕ×ℕ) := [(0,0),(5,8),(1,4),(2,2),(3,6),(0,3),(1,1),(2,5),(4,7)]
private def exceptions : List ℕ := [8,25,26,42,43,44,59,60,61,62,76,77,78,79,80,90,91,92,93,94,95,96,97,98,108,109,110,111,112,113,114,115,116,126,127,128,129,130,131,132,133,134,144,145,146,162,163,180]
private theorem geometry : ∀ a b : Fin 17, a.val ≤ b.val →
    windowTest 17 11 8 a.val b.val windows=true ∨ a.val*17+b.val∈exceptions := by decide +kernel
theorem covered {a b : ℕ} (ab : a ≤ b) (hp : b < 17) :
    (∃ v u,GoodWindow 17 11 8 a b v u) ∨ ¬survives 17 275 (rowFamily 17 10 a b) := by
  rcases geometry ⟨a,ab.trans_lt hp⟩ ⟨b,hp⟩ ab with good|other
  · exact Or.inl (choose_window good)
  · right
    change a*17+b∈exceptions at other
    simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31|h32|h33|h34|h35|h36|h37|h38|h39|h40|h41|h42|h43|h44|h45|h46|h47
    · have aa : a=0 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas0e8.ruled_out
    · have aa : a=1 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas1e8.ruled_out
    · have aa : a=1 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas1e9.ruled_out
    · have aa : a=2 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas2e8.ruled_out
    · have aa : a=2 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas2e9.ruled_out
    · have aa : a=2 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas2e10.ruled_out
    · have aa : a=3 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas3e8.ruled_out
    · have aa : a=3 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas3e9.ruled_out
    · have aa : a=3 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas3e10.ruled_out
    · have aa : a=3 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas3e11.ruled_out
    · have aa : a=4 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas4e8.ruled_out
    · have aa : a=4 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas4e9.ruled_out
    · have aa : a=4 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas4e10.ruled_out
    · have aa : a=4 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas4e11.ruled_out
    · have aa : a=4 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas4e12.ruled_out
    · have aa : a=5 := by omega
      have bb : b=5 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e5.ruled_out
    · have aa : a=5 := by omega
      have bb : b=6 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e6.ruled_out
    · have aa : a=5 := by omega
      have bb : b=7 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e7.ruled_out
    · have aa : a=5 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e8.ruled_out
    · have aa : a=5 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e9.ruled_out
    · have aa : a=5 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e10.ruled_out
    · have aa : a=5 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e11.ruled_out
    · have aa : a=5 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e12.ruled_out
    · have aa : a=5 := by omega
      have bb : b=13 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas5e13.ruled_out
    · have aa : a=6 := by omega
      have bb : b=6 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e6.ruled_out
    · have aa : a=6 := by omega
      have bb : b=7 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e7.ruled_out
    · have aa : a=6 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e8.ruled_out
    · have aa : a=6 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e9.ruled_out
    · have aa : a=6 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e10.ruled_out
    · have aa : a=6 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e11.ruled_out
    · have aa : a=6 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e12.ruled_out
    · have aa : a=6 := by omega
      have bb : b=13 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e13.ruled_out
    · have aa : a=6 := by omega
      have bb : b=14 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas6e14.ruled_out
    · have aa : a=7 := by omega
      have bb : b=7 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e7.ruled_out
    · have aa : a=7 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e8.ruled_out
    · have aa : a=7 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e9.ruled_out
    · have aa : a=7 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e10.ruled_out
    · have aa : a=7 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e11.ruled_out
    · have aa : a=7 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e12.ruled_out
    · have aa : a=7 := by omega
      have bb : b=13 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e13.ruled_out
    · have aa : a=7 := by omega
      have bb : b=14 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e14.ruled_out
    · have aa : a=7 := by omega
      have bb : b=15 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas7e15.ruled_out
    · have aa : a=8 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas8e8.ruled_out
    · have aa : a=8 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas8e9.ruled_out
    · have aa : a=8 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas8e10.ruled_out
    · have aa : a=9 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas9e9.ruled_out
    · have aa : a=9 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas9e10.ruled_out
    · have aa : a=10 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo17Linhas10e10.ruled_out

#print axioms covered
end Erdos142DomainProof.W17Lotes
