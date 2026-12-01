import FlorestaDeBlocos101
import RodadasDeLayout101
import LiteraisDeCertificados101

namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142Packed Erdos142QuarterAtlas Erdos142Streaming

/-- Use the checked packed predicate for all roots in one batch. -/
def certify (forest : Forest) (t : Layout) (mode : ℕ) (wide narrow : Sheet)
    (bits page : ℕ) (paths : forestLayout forest=t)
    (witnesses : layoutChecksFast t mode wide narrow 35 20 = true) : Exclusion 35 20 bits page := by
  rw [layoutChecksFast_eq, decide_eq_true_eq] at witnesses
  exact certifiedForest forest t mode wide narrow _ _ bits page paths witnesses.1 witnesses.2.1 witnesses.2.2

#print axioms certify
end Erdos142UpperThirtyFive
