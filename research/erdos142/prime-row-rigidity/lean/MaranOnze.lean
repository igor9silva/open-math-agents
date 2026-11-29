import CandidatosDasFaixas
import LimitesDosTracosPequenos
import ArvoresOnze

namespace Erdos142DomainProof
open Erdos142PrimeRigidity Erdos142MixedPlateau

theorem maran_11 : w₂ 11 13=113 :=
  finite_maran (p:=11) (cap:=10) (by decide) (by decide)
    (by omega) P11.domains_exhausted

#print axioms maran_11
end Erdos142DomainProof
