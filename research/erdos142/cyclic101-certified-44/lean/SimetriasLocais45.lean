import Orbita45R000
import Orbita45R001
import Orbita45R010
import Orbita45R011
import Orbita45R100
import Orbita45R101
import Orbita45R110
import Orbita45R111
namespace Erdos142PolyCertificate45Data
theorem orbit_check : polynomial.valid rep 228=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨checkR000,checkR001⟩,Bool.and_eq_true_iff.mpr ⟨checkR010,checkR011⟩⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨checkR100,checkR101⟩,Bool.and_eq_true_iff.mpr ⟨checkR110,checkR111⟩⟩⟩
#print axioms orbit_check
end Erdos142PolyCertificate45Data
