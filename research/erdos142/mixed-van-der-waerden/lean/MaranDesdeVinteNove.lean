import MaranPelasJanelas
import UmaJanelaComUmaMarca
import TestesDasJanelasCurtas
import MaranAPartirDeQuarentaEUm

namespace Erdos142DomainProof
open Erdos142PrimeRigidity Erdos142MixedPlateau
set_option maxHeartbeats 1800000

theorem maran_29 : w₂ 29 31=815 :=
  maran_by_windows (p:=29) (cap:=12) (A:=9) (by decide) (by decide) (by decide) (by decide)
    flat29 (no_two_9 (by decide)) (no_small_cover (by decide) (by decide))
    (fun ab br => Or.inl (two_mark_window ab (by omega) (by decide) (by decide) (by decide)))

theorem maran_31 : w₂ 31 33=933 :=
  maran_by_windows (p:=31) (cap:=12) (A:=9) (by decide) (by decide) (by decide) (by decide)
    flat31 (no_two_9 (by decide)) (no_small_cover (by decide) (by decide))
    (fun ab br => Or.inl (two_mark_window ab (by omega) (by decide) (by decide) (by decide)))

theorem maran_37 : w₂ 37 39=1335 :=
  maran_by_windows (p:=37) (cap:=12) (A:=10) (by decide) (by decide) (by decide) (by decide)
    flat37 (no_two_10 (by decide)) (no_small_cover (by decide) (by decide))
    (fun ab br => Or.inl (two_mark_window ab (by omega) (by decide) (by decide) (by decide)))

theorem maran_from_29 {p : ℕ} (prime : p.Prime) (low : 29≤p) :
    w₂ p (p+2)=p*(p-1)+3 := by
  by_cases high : 41≤p
  · exact maran_from_41 prime high
  have small : p≤40 := by omega
  interval_cases p <;> first | exact maran_29 | exact maran_31 | exact maran_37 | norm_num1 at prime

#print axioms maran_from_29
end Erdos142DomainProof
