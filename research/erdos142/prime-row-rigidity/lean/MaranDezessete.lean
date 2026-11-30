import MaranPelasJanelas
import TestesDasJanelasCurtas
import LimitesDosTracosPequenos
import JanelasDezesseteEmLotes

namespace Erdos142DomainProof
open Erdos142PrimeRigidity Erdos142MixedPlateau

theorem maran_17 : w₂ 17 19=275 :=
  maran_by_windows (p:=17) (cap:=10) (A:=8) (by decide) (by decide) (by decide) (by decide)
    flat17 (no_two_8 (by decide)) (no_eleven_cover (by decide)) W17Lotes.covered

#print axioms maran_17
end Erdos142DomainProof
