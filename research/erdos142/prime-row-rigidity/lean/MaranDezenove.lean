import MaranPelasJanelas
import TestesDasJanelasCurtas
import LimitesDosTracosPequenos
import JanelasDezenoveEmLotes

namespace Erdos142DomainProof
open Erdos142PrimeRigidity Erdos142MixedPlateau

theorem maran_19 : w₂ 19 21=345 :=
  maran_by_windows (p:=19) (cap:=11) (A:=8) (by decide) (by decide) (by decide) (by decide)
    flat19 (no_two_8 (by decide)) (no_twelve_cover (by decide)) W19Lotes.covered

#print axioms maran_19
end Erdos142DomainProof
