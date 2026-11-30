import PeriodoDosLocaisOmitidos

/-! The displacement of each omitted site from its regular column is
monotone and has a short range. Sliding residue windows force it to
repeat modulo a modulus wider than that range, hence to be constant. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites
set_option maxHeartbeats 1800000

theorem phase_bounds {p m c n i : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (short : ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+p) (i1 : 0 < i) (ic : i < c) :
    y i ≤ i*p+m ∧ i*p+n+1 ≤ y i+m+c*p := by
  have begin_:=unit_gap ord kp hit (j:=0) (by omega)
  rw [ord.first,Nat.zero_add] at begin_
  have first:=advance (a:=1) (b:=i) (s:=p) (by omega) (fun j j1 ji => short j (by omega) (by omega))
  have last_:=advance (a:=i) (b:=c-1) (s:=p) (by omega) (fun j ij jc => short j (by omega) (by omega))
  have terminal:=unit_gap ord kp hit (j:=c-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c by omega),ord.last_] at terminal
  have cut:=congrArg (·*p) (show c=i+(c-1-i)+1 by omega)
  have cut':=congrArg (·*p) (show i=i-1+1 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at cut cut'
  omega

/-- A complete classification of the possible index offsets. Each
hitting set in the stated range is a translate of the regular column. -/
theorem one_phase {p m d c n t slack : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (kp : 0 < p+m) (hit : hits (p+m) n H)
    (d2 : 2 ≤ d) (dc : d < c) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1)+slack ≤ p+m) (price : m*(2*d+t+1)+slack ≤ p+m)
    (long : c*p ≤ n+slack) (tp : 0 < t) (room : t+2 ≤ c) (narrow : c*p+2*m ≤ n+t) :
    ∃ b,b+n+1 ≤ c*p+2*m ∧ ∀ i,0 < i → i < c → y i+b=m+i*p := by
  let u (i : ℕ):=i*p+m-y i
  have short (j : ℕ) (j1 : 0 < j) (jc : j+1 < c) := no_long_spacing ord kp hit d2 dc cover cost long j j1 jc
  have bounds (i : ℕ) (i1 : 0 < i) (ic : i < c) := phase_bounds ord kp hit short i1 ic
  have id_ (i : ℕ) (i1 : 0 < i) (ic : i < c) : y i+u i=i*p+m := by
    have b:=bounds i i1 ic
    dsimp only [u];omega
  have small (i : ℕ) (i1 : 0 < i) (ic : i < c) : u i+n+1 ≤ c*p+2*m := by
    have b:=bounds i i1 ic
    have v:=id_ i i1 ic
    omega
  have mono {a z : ℕ} (a1 : 0 < a) (az : a ≤ z) (zc : z < c) : u a ≤ u z := by
    have step (j : ℕ) (aj : a ≤ j) (jz : j < z) : u j+0 ≤ u (j+1) := by
      have old:=id_ j (by omega) (by omega)
      have next:=id_ (j+1) (by omega) (by omega)
      rw [Nat.succ_mul] at next
      have inc:=short j (by omega) (by omega)
      omega
    simpa using accumulate az step
  have repeat_ (i : ℕ) (i1 : 0 < i) (ic : i+t < c) : u i=u (i+t) := by
    have mod_:=periodic_holes ord kp hit d2 cover price long tp i1 ic
    have off : i ≡ i+t [MOD t] := by change i%t=(i+t)%t;rw [Nat.add_mod_right]
    have base : y i+u i ≡ y (i+t)+u (i+t) [MOD t] := by
      rw [id_ i i1 (by omega),id_ (i+t) (by omega) ic]
      exact (off.mul_right p).add_right m
    have l:=small i i1 (by omega)
    have r:=small (i+t) (by omega) ic
    exact (mod_.add_left_cancel base).eq_of_lt_of_lt (by omega) (by omega)
  have next (j : ℕ) (j1 : 0 < j) (jc : j+1 < c) : u j=u (j+1) := by
    let a:=min j (c-1-t)
    have a1 : 0 < a := by dsimp only [a];omega
    have aj : a ≤ j := min_le_left ..
    have stop : a+t < c := by dsimp only [a];omega
    have next_ : j+1 ≤ a+t := by dsimp only [a];omega
    have same:=repeat_ a a1 stop
    have mid:=mono a1 aj (by omega : j < c)
    have mid':=mono (by omega : 0 < j+1) next_ stop
    have incr:=mono j1 (by omega : j ≤ j+1) jc
    omega
  refine ⟨u 1,small 1 (by omega) (by omega),?_⟩
  intro i i1 ic
  have flat : u 1=u i := by
    induction i,i1 using Nat.le_induction with
    | base => rfl
    | succ i i1 ih => exact (ih (by omega)).trans (next i i1 ic)
  rw [flat,id_ i i1 ic,Nat.add_comm]

#print axioms phase_bounds
#print axioms one_phase
end Erdos142OrderedSites
