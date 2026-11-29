import Local2Part000
import Local2Part001
import Local2Part002
import Local2Part003
import Local2Part004
import Local2Part005
import Local2Part006
import Local2Part007
import Local2Part008
import Local2Part009
import Local2Part010
import Local2Part011
import Local2Part012
import Local2Part013
import Local2Part014
import Local2Part015

namespace Local2Result
open Finset Erdos142Reduction Erdos142Classes

theorem stable (i : Fin 16) {A : Finset G} (free : Free A)
    (loss : (representative i \ A).card≤2) : (A \ representative i).card≤2 := by
  fin_cases i
  · exact Local2Part000.stable free loss
  · exact Local2Part001.stable free loss
  · exact Local2Part002.stable free loss
  · exact Local2Part003.stable free loss
  · exact Local2Part004.stable free loss
  · exact Local2Part005.stable free loss
  · exact Local2Part006.stable free loss
  · exact Local2Part007.stable free loss
  · exact Local2Part008.stable free loss
  · exact Local2Part009.stable free loss
  · exact Local2Part010.stable free loss
  · exact Local2Part011.stable free loss
  · exact Local2Part012.stable free loss
  · exact Local2Part013.stable free loss
  · exact Local2Part014.stable free loss
  · exact Local2Part015.stable free loss

#print axioms stable
end Local2Result
