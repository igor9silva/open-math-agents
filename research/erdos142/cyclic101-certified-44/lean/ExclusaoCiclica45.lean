import ExclusaoPorPaginas45
import JanelaPositiva45
import SimetriasLocais45
import PesosLocais45

namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000

theorem upper {A : Finset K} (safe : Erdos142Reduction.Free A) : A.card≤44 :=
  Erdos142PolyCertificate45.excludes_pages polynomial rep 228 tag runs orbit_check model_check weight_check
    supported valid_runs local_check offset_check safe
#print axioms upper
end Erdos142PolyCertificate45Data
