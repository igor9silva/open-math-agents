import FlorestaM40G011F00
import FlorestaM40G011F01
import FlorestaM40G011F02
import FlorestaM40G011F03
namespace FlorestaM40G011
open Erdos142QuarterForest
def guard : Exclusion 39 22 18 4 := (Exclusion.merge (Exclusion.merge FlorestaM40G011F00.guard FlorestaM40G011F01.guard) (Exclusion.merge FlorestaM40G011F02.guard FlorestaM40G011F03.guard))
#print axioms guard
end FlorestaM40G011
