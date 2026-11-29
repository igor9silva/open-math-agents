import JanelaPositiva46
import SimetriasLocais46
import PesosLocais46

namespace Erdos142PolyCertificate46Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000

theorem upper {A : Finset K} (safe : Erdos142Reduction.Free A) : A.card≤45 :=
  Erdos142PolyCertificate46.excludes polynomial rep 159 tag runs orbit_check model_check weight_check
    supported valid_runs local_check offset_check safe
#print axioms upper
end Erdos142PolyCertificate46Data
