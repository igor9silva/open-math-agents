import MaranPelasJanelas
import TestesDasJanelasCurtas
import LimitesDosTracosPequenos
import JanelasVinteTres

namespace Erdos142DomainProof
open Erdos142PrimeRigidity Erdos142MixedPlateau

theorem maran_23 : w₂ 23 25=509 :=
  maran_by_windows (p:=23) (cap:=11) (A:=8) (by decide) (by decide) (by decide) (by decide)
    flat23 (no_two_8 (by decide)) (no_twelve_cover (by decide)) W23.covered

#print axioms maran_23
end Erdos142DomainProof
