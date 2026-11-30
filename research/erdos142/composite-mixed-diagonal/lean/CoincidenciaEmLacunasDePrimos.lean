import PrimosAntesDeComprimentosCompostos

/-! In every sufficiently short prime gap, entire bands of endpoints have
the same extremal cardinality for many consecutive progression lengths.
Factorial gaps supply arbitrarily many such lengths arbitrarily far out. -/
namespace Erdos142OrderedSites
open Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 1800000

theorem shared_band {p M c n : ℕ} (pr : p.Prime) (whole : composite_run p M) (room : 3*M ≤ p.sqrt)
    (start : (p+M).sqrt < c) (last_ : c < p) (nl : c*p+2*M ≤ n) (nh : n ≤ (c+1)*p+3) :
    ∀ m,2 ≤ m → m ≤ M → r (p+m) n=n-c := by
  intro m m2 mM
  have run : composite_run p m := fun v vp vm => whole v vp (by omega)
  have paid : 3*m ≤ (p+m).sqrt :=
    (show 3*m ≤ p.sqrt by omega).trans (Nat.sqrt_le_sqrt (Nat.le_add_right ..))
  have dl:=(Nat.sqrt_le_sqrt (show p+m ≤ p+M by omega)).trans_lt start
  have one:=(prime_gap_row (c:=c) pr m2 run paid dl (by omega)).1
  have two:=(prime_gap_row (c:=c+1) pr m2 run paid (by omega) (by omega)).1
  have lo:=(threshold (k:=p+m) (c:=c) (n:=n) (by omega)).mp (by omega)
  have hi : holes (p+m) n < c+1 := by
    by_contra! bad
    have:=(threshold (k:=p+m) (by omega)).mpr bad
    omega
  have cap:=Erdos142ScaleLoss.interval_cap (p+m) n
  unfold holes at lo hi;omega

/-- The elementary factorial construction, with the preceding prime as
the origin and a prescribed lower bound on that prime. -/
theorem preceding_prime (M B : ℕ) : ∃ p, B ≤ p ∧ p.Prime ∧ composite_run p M := by
  obtain ⟨q,qB,prime⟩:=Nat.exists_infinite_primes (max B (M+1))
  let F:=q.factorial
  let p:=Nat.findGreatest Nat.Prime (F+1)
  have qf : q ≤ F+1 := (Nat.self_le_factorial q).trans (Nat.le_succ _)
  have qp : q ≤ p := Nat.le_findGreatest qf prime
  have pf : p ≤ F+1 := Nat.findGreatest_le _
  have pp : p.Prime := Nat.findGreatest_spec qf prime
  have fq : M+1 ≤ q := (le_max_right ..).trans qB
  have Fp : 0 < F := Nat.factorial_pos _
  refine ⟨p,((le_max_left ..).trans qB).trans qp,pp,?_⟩
  intro v vp high
  by_cases early : v ≤ F+1
  · exact Nat.findGreatest_is_greatest vp early
  let j:=v-F
  have j2 : 2 ≤ j := by dsimp [j];omega
  have jq : j ≤ q := by dsimp [j];omega
  have jf : j∣F := Nat.dvd_factorial (by omega) jq
  have jv : j∣v := by
    have sum:=dvd_add jf (dvd_refl j)
    rwa [show F+j=v by dsimp only [j];omega] at sum
  intro pru
  rcases (Nat.dvd_prime pru).mp jv with one|eq <;> dsimp only [j] at * <;> omega

/-- Arbitrarily far out, an entire strip of any prescribed number of
consecutive endpoints has identical extremal size at lengths p+2,...,p+M.
The endpoints lie near p² and lose exactly p−1 sites. -/
theorem arbitrarily_large_shared_bands (M W B : ℕ) (M2 : 2 ≤ M) :
    ∃ p, B ≤ p ∧ p.Prime ∧ ∀ t,t < W → ∀ m,2 ≤ m → m ≤ M →
      r (p+m) ((p-1)*p+2*M+t)=((p-1)*p+2*M+t)-(p-1) := by
  let lim:=max B (max ((3*M)*(3*M)) (W+2*M+8))
  obtain ⟨p,large,pr,run⟩:=preceding_prime M lim
  have q:=(le_max_right B _).trans large
  have sq:=((le_max_left ..).trans q : (3*M)*(3*M) ≤ p)
  have size:=((le_max_right ..).trans q : W+2*M+8 ≤ p)
  have root : (p+M).sqrt < p-1 := by
    by_contra! wrong
    have upper:=(Nat.mul_le_mul wrong wrong).trans (Nat.sqrt_le (p+M))
    have eq:=Nat.sub_add_cancel (show 1 ≤ p by omega)
    have prod:=Nat.mul_le_mul_left (p-1) (show 3 ≤ p-1 by omega)
    omega
  refine ⟨p,(le_max_left ..).trans large,pr,?_⟩
  intro t tw m m2 mM
  apply shared_band (p:=p) (M:=M) (c:=p-1) pr run (Nat.le_sqrt.mpr sq) root (by omega) (by omega) _ m m2 mM
  rw [Nat.succ_mul (p-1) p];omega

theorem eleven_lengths {c n : ℕ} (lo : 37 ≤ c) (hi : c < 1327)
    (start : c*1327+24 ≤ n) (finish : n ≤ (c+1)*1327+3) :
    ∀ m,2 ≤ m → m ≤ 12 → r (1327+m) n=n-c := by
  apply shared_band (p:=1327) (M:=12) (by norm_num) _ (Nat.le_sqrt.mpr (by decide))
    ((Nat.sqrt_lt.mpr (show 1327+12 < 37*37 by decide)).trans_le lo) hi start finish
  intro v low high
  interval_cases v <;> norm_num

#print axioms shared_band
#print axioms arbitrarily_large_shared_bands
#print axioms eleven_lengths
end Erdos142OrderedSites
