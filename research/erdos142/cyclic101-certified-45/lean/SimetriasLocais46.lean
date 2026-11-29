import RamosLeft46
import RamosRight46

namespace Erdos142PolyCertificate46Data
theorem orbit_check : polynomial.valid rep 159=true :=
  Bool.and_eq_true_iff.mpr ⟨checkedLeft,checkedRight⟩
#print axioms orbit_check
end Erdos142PolyCertificate46Data
