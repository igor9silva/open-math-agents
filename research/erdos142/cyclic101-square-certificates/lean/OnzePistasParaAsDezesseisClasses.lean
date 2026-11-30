import OnzePositivosK0
import OnzePositivosK1
import OnzePositivosK2
import OnzePositivosK3
import OnzePositivosK4
import OnzePositivosK5
import OnzePositivosK6
import OnzePositivosK7
import OnzePositivosK8
import OnzePositivosK9
import OnzePositivosK10
import OnzePositivosK11
import OnzePositivosK12
import OnzePositivosK13
import OnzePositivosK14
import OnzePositivosK15
import TamanhosDefinidoresAfins101
namespace Erdos142DefiningSets
open Finset Erdos142Reduction Erdos142Classes
open Erdos142ClassOrbits Erdos142AffineNormal Erdos142SquareExamples
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
private theorem record {K R S : Finset G} (count : K.card=11) (included : K⊆S)
    (unique : ∀ A : Finset G, Free A → K⊆A → 31≤A.card → A=S) (eq : S=R) :
    11∈definingSizes R := by
  refine ⟨K,count,eq ▸ included,?_⟩
  rintro A ⟨safe,large⟩ inside
  exact (unique A safe inside large).trans eq
theorem representatives_eleven (i : Fin 16) : 11∈definingSizes (representative i) := by
  fin_cases i
  · exact record OnzePositivosK0.concrete.1 OnzePositivosK0.concrete.2.1 OnzePositivosK0.unique (by decide +kernel)
  · exact record OnzePositivosK1.concrete.1 OnzePositivosK1.concrete.2.1 OnzePositivosK1.unique (by decide +kernel)
  · exact record OnzePositivosK2.concrete.1 OnzePositivosK2.concrete.2.1 OnzePositivosK2.unique (by decide +kernel)
  · exact record OnzePositivosK3.concrete.1 OnzePositivosK3.concrete.2.1 OnzePositivosK3.unique (by decide +kernel)
  · exact record OnzePositivosK4.concrete.1 OnzePositivosK4.concrete.2.1 OnzePositivosK4.unique (by decide +kernel)
  · exact record OnzePositivosK5.concrete.1 OnzePositivosK5.concrete.2.1 OnzePositivosK5.unique (by decide +kernel)
  · exact record OnzePositivosK6.concrete.1 OnzePositivosK6.concrete.2.1 OnzePositivosK6.unique (by decide +kernel)
  · exact record OnzePositivosK7.concrete.1 OnzePositivosK7.concrete.2.1 OnzePositivosK7.unique (by decide +kernel)
  · exact record OnzePositivosK8.concrete.1 OnzePositivosK8.concrete.2.1 OnzePositivosK8.unique (by decide +kernel)
  · exact record OnzePositivosK9.concrete.1 OnzePositivosK9.concrete.2.1 OnzePositivosK9.unique (by decide +kernel)
  · exact record OnzePositivosK10.concrete.1 OnzePositivosK10.concrete.2.1 OnzePositivosK10.unique (by decide +kernel)
  · exact record OnzePositivosK11.concrete.1 OnzePositivosK11.concrete.2.1 OnzePositivosK11.unique (by decide +kernel)
  · exact record OnzePositivosK12.concrete.1 OnzePositivosK12.concrete.2.1 OnzePositivosK12.unique (by decide +kernel)
  · exact record OnzePositivosK13.concrete.1 OnzePositivosK13.concrete.2.1 OnzePositivosK13.unique (by decide +kernel)
  · exact record OnzePositivosK14.concrete.1 OnzePositivosK14.concrete.2.1 OnzePositivosK14.unique (by decide +kernel)
  · exact record OnzePositivosK15.concrete.1 OnzePositivosK15.concrete.2.1 OnzePositivosK15.unique (by decide +kernel)
theorem all_orbits_eleven {A : Finset G} (member : A∈family univ) :
    11∈definingSizes A := by
  obtain ⟨i,_,u,v,nz,eq⟩:=mem_family.mp member
  have related : A∈orbitOf (representative i) := in_orbit.mpr ⟨u,v,nz,eq⟩
  rw [global_sizes_affine related]
  exact representatives_eleven i
#print axioms representatives_eleven
#print axioms all_orbits_eleven
end Erdos142DefiningSets
