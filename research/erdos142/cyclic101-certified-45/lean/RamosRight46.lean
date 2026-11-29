import RamoNear46
import RamoFar46
namespace Erdos142PolyCertificate46Data
theorem checkedRight : (polynomial.secondChild).valid rep 159=true :=
  Bool.and_eq_true_iff.mpr ⟨checkedNear,checkedFar⟩
#print axioms checkedRight
end Erdos142PolyCertificate46Data
