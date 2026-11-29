import CandidatosDasFaixas
import LimitesDosTracosPequenos
import ArvoresTrezeEmLotes

namespace Erdos142DomainProof
open Erdos142PrimeRigidity Erdos142MixedPlateau

theorem maran_13 : w₂ 13 15=159 :=
  finite_maran (p:=13) (cap:=10) (by decide) (by decide)
    (fun _ => no_eleven_cover (by decide)) P13Lotes.domains_exhausted

#print axioms maran_13
end Erdos142DomainProof
