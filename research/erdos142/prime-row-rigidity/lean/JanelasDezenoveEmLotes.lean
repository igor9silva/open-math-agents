import CortesPrimo19Linhas2e10
import CortesPrimo19Linhas3e10
import CortesPrimo19Linhas3e11
import CortesPrimo19Linhas4e10
import CortesPrimo19Linhas4e11
import CortesPrimo19Linhas4e12
import CortesPrimo19Linhas5e10
import CortesPrimo19Linhas5e11
import CortesPrimo19Linhas5e12
import CortesPrimo19Linhas5e13
import CortesPrimo19Linhas6e6
import CortesPrimo19Linhas6e7
import CortesPrimo19Linhas6e8
import CortesPrimo19Linhas6e9
import CortesPrimo19Linhas6e10
import CortesPrimo19Linhas6e11
import CortesPrimo19Linhas6e12
import CortesPrimo19Linhas6e13
import CortesPrimo19Linhas6e14
import CortesPrimo19Linhas7e7
import CortesPrimo19Linhas7e8
import CortesPrimo19Linhas7e9
import CortesPrimo19Linhas7e10
import CortesPrimo19Linhas7e11
import CortesPrimo19Linhas7e12
import CortesPrimo19Linhas7e13
import CortesPrimo19Linhas7e14
import CortesPrimo19Linhas7e15
import CortesPrimo19Linhas8e8
import CortesPrimo19Linhas8e9
import CortesPrimo19Linhas8e10
import CortesPrimo19Linhas8e11
import CortesPrimo19Linhas9e9
import CortesPrimo19Linhas9e10
import CortesPrimo19Linhas9e11
import CortesPrimo19Linhas10e10
import CortesPrimo19Linhas10e11
import CortesPrimo19Linhas11e11
import EscolhaDaJanela

namespace Erdos142DomainProof.W19Lotes
set_option maxHeartbeats 0
set_option maxRecDepth 10000
private def windows : List (ℕ×ℕ) := [(0,0),(6,8),(0,4),(6,10),(3,7),(2,2),(1,5),(4,8),(2,6),(3,3)]
private def exceptions : List ℕ := [48,67,68,86,87,88,105,106,107,108,120,121,122,123,124,125,126,127,128,140,141,142,143,144,145,146,147,148,160,161,162,163,180,181,182,200,201,220]
private theorem geometry : ∀ a b : Fin 19, a.val ≤ b.val →
    windowTest 19 12 8 a.val b.val windows=true ∨ a.val*19+b.val∈exceptions := by decide +kernel
theorem covered {a b : ℕ} (ab : a ≤ b) (hp : b < 19) :
    (∃ v u,GoodWindow 19 12 8 a b v u) ∨ ¬survives 19 345 (rowFamily 19 11 a b) := by
  rcases geometry ⟨a,ab.trans_lt hp⟩ ⟨b,hp⟩ ab with good|other
  · exact Or.inl (choose_window good)
  · right
    change a*19+b∈exceptions at other
    simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31|h32|h33|h34|h35|h36|h37
    · have aa : a=2 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas2e10.ruled_out
    · have aa : a=3 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas3e10.ruled_out
    · have aa : a=3 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas3e11.ruled_out
    · have aa : a=4 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas4e10.ruled_out
    · have aa : a=4 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas4e11.ruled_out
    · have aa : a=4 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas4e12.ruled_out
    · have aa : a=5 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas5e10.ruled_out
    · have aa : a=5 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas5e11.ruled_out
    · have aa : a=5 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas5e12.ruled_out
    · have aa : a=5 := by omega
      have bb : b=13 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas5e13.ruled_out
    · have aa : a=6 := by omega
      have bb : b=6 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e6.ruled_out
    · have aa : a=6 := by omega
      have bb : b=7 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e7.ruled_out
    · have aa : a=6 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e8.ruled_out
    · have aa : a=6 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e9.ruled_out
    · have aa : a=6 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e10.ruled_out
    · have aa : a=6 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e11.ruled_out
    · have aa : a=6 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e12.ruled_out
    · have aa : a=6 := by omega
      have bb : b=13 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e13.ruled_out
    · have aa : a=6 := by omega
      have bb : b=14 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas6e14.ruled_out
    · have aa : a=7 := by omega
      have bb : b=7 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e7.ruled_out
    · have aa : a=7 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e8.ruled_out
    · have aa : a=7 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e9.ruled_out
    · have aa : a=7 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e10.ruled_out
    · have aa : a=7 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e11.ruled_out
    · have aa : a=7 := by omega
      have bb : b=12 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e12.ruled_out
    · have aa : a=7 := by omega
      have bb : b=13 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e13.ruled_out
    · have aa : a=7 := by omega
      have bb : b=14 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e14.ruled_out
    · have aa : a=7 := by omega
      have bb : b=15 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas7e15.ruled_out
    · have aa : a=8 := by omega
      have bb : b=8 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas8e8.ruled_out
    · have aa : a=8 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas8e9.ruled_out
    · have aa : a=8 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas8e10.ruled_out
    · have aa : a=8 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas8e11.ruled_out
    · have aa : a=9 := by omega
      have bb : b=9 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas9e9.ruled_out
    · have aa : a=9 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas9e10.ruled_out
    · have aa : a=9 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas9e11.ruled_out
    · have aa : a=10 := by omega
      have bb : b=10 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas10e10.ruled_out
    · have aa : a=10 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas10e11.ruled_out
    · have aa : a=11 := by omega
      have bb : b=11 := by omega
      simpa only [aa,bb] using CortesPrimo19Linhas11e11.ruled_out

#print axioms covered
end Erdos142DomainProof.W19Lotes
