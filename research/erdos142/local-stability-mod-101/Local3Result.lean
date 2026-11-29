import Local3Part000
import Local3Part001
import Local3Part002
import Local3Part003
import Local3Part004
import Local3Part005
import Local3Part006
import Local3Part007
import Local3Part008
import Local3Part009
import Local3Part010
import Local3Part011
import Local3Part012
import Local3Part013
import Local3Part014
import Local3Part015

namespace Local3Result
open Finset Erdos142Reduction Erdos142Classes

theorem stable (i : Fin 16) {A : Finset G} (free : Free A)
    (loss : (representative i \ A).card≤3) : (A \ representative i).card≤3 := by
  fin_cases i
  · exact Local3Part000.stable free loss
  · exact Local3Part001.stable free loss
  · exact Local3Part002.stable free loss
  · exact Local3Part003.stable free loss
  · exact Local3Part004.stable free loss
  · exact Local3Part005.stable free loss
  · exact Local3Part006.stable free loss
  · exact Local3Part007.stable free loss
  · exact Local3Part008.stable free loss
  · exact Local3Part009.stable free loss
  · exact Local3Part010.stable free loss
  · exact Local3Part011.stable free loss
  · exact Local3Part012.stable free loss
  · exact Local3Part013.stable free loss
  · exact Local3Part014.stable free loss
  · exact Local3Part015.stable free loss

#print axioms stable
end Local3Result
