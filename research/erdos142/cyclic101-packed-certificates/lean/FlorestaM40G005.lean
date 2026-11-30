import FlorestaM40G005F00
import FlorestaM40G005F01
import FlorestaM40G005F02
import FlorestaM40G005F03
namespace FlorestaM40G005
open Erdos142QuarterForest
def guard : Exclusion 39 22 18 2 := (Exclusion.merge (Exclusion.merge FlorestaM40G005F00.guard FlorestaM40G005F01.guard) (Exclusion.merge FlorestaM40G005F02.guard FlorestaM40G005F03.guard))
#print axioms guard
end FlorestaM40G005
