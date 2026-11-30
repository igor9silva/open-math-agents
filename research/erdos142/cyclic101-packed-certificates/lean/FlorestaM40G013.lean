import FlorestaM40G013F00
import FlorestaM40G013F01
import FlorestaM40G013F02
import FlorestaM40G013F03
import FlorestaM40G013F04
namespace FlorestaM40G013
open Erdos142QuarterForest
def guard : Exclusion 39 22 18 4 := (Exclusion.merge (Exclusion.merge FlorestaM40G013F00.guard FlorestaM40G013F01.guard) (Exclusion.merge FlorestaM40G013F02.guard (Exclusion.merge FlorestaM40G013F03.guard FlorestaM40G013F04.guard)))
#print axioms guard
end FlorestaM40G013
