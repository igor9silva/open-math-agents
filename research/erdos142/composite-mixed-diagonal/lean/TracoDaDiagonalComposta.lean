import QuedasDeDuasUnidades
import ResiduosDoTraco
import CadeiaDiagonalMaximal
import DuasEscalasDeLinhas

/-! In three blocks of singleton rows for the composite diagonal, one
long clean block forces an arithmetic line with spacing k−2. -/
namespace Erdos142Composite
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2400000

private theorem telescope_drop {L s : ℕ} {f : ℕ → ℕ}
    (step : ∀ i,i+1<L → f (i+1)+s ≤ f i) {i v : ℕ} (iv : i ≤ v) (vl : v < L) :
    f v+s*v ≤ f i+s*i := by
  induction v,iv using Nat.le_induction with
  | base => exact le_rfl
  | succ v iv ih =>
    have old:=ih (by omega)
    have next:=step v vl
    rw [Nat.mul_succ]
    omega

private theorem tilted {k A : ℕ} {c : ℕ → ℕ} (h : Trace k A c)
    (fall : ∀ i,i+1<A → c (i+1)+2 ≤ c i) : Trace k A (fun i => c i+2*i) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have cmp:=telescope_drop fall (Nat.zero_le i) hi
    have low:=(h.bounded i hi).1
    have high:=(h.bounded 0 (by omega)).2
    omega
  · intro i v iv vl
    exact telescope_drop fall iv vl
  · intro i d dp hi
    have dv:=h.divisible i d dp hi
    have down:=h.decreasing i (i+d) (Nat.le_add_right ..) hi
    have cost:=telescope_drop fall (Nat.le_add_right i d) hi
    have eq : (c i+2*i)-(c (i+d)+2*(i+d))=(c i-c (i+d))-2*d := by omega
    rw [eq]
    exact Nat.dvd_sub dv (dvd_mul_left d 2)

theorem composite_trace_by_pairs {k N u A d : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (odd : Odd k)
    (kp : 0 < k) (room : (u+A)*k ≤ N) (hit : hits k N H) (run : SingletonRun k u A H c)
    (long : 2 ≤ A) (propagate : ∀ {f : ℕ → ℕ},Trace k A f → ∀ {i : ℕ},i+1<A →
      f i=f (i+1) → ∀ v,v<A → f v=f 0)
    (spread : k ≤ 4*(A-1)) (factor : d∣k) (d1 : 1 < d) (dA : d ≤ A) :
    ∀ i,i<A → c i+2*i=c 0 := by
  let h:=run_trace kp room hit run
  have none (i : ℕ) (hi : i+1<A) : c i≠c (i+1) := by
    intro eq
    have flat:=propagate h hi eq
    have distinct:=run_noncollision kp room hit run (i:=0) (v:=1) (d:=d) (by decide) (by omega) (by omega) dA
    have mod0:=Nat.mod_eq_zero_of_dvd factor
    apply distinct
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul,flat 1 (by omega),Nat.add_mod k,mod0]
    simp
  have fall (i : ℕ) (hi : i+1<A) : c (i+1)+2 ≤ c i := by
    have down:=h.decreasing i (i+1) (Nat.le_succ _) hi
    have ne:=none i hi
    have even_:=adjacent_even odd kp room hit run hi
    omega
  have pair : ∃ i,i+1<A ∧ c i=c (i+1)+2 := by
    by_contra! no
    have four (i : ℕ) (hi : i+1<A) : c (i+1)+4 ≤ c i := by
      have lower:=fall i hi
      have forbid:=no i hi
      have even_:=adjacent_even odd kp room hit run hi
      omega
    have drop:=telescope_drop four (i:=0) (v:=A-1) (Nat.zero_le _) (by omega)
    have low:=(h.bounded (A-1) (by omega)).1
    have cap:=(h.bounded 0 (by omega)).2
    omega
  obtain ⟨i,hi,pair⟩:=pair
  have flat:=propagate (tilted h fall) hi (by omega)
  intro v hv;simpa only [Nat.mul_zero,Nat.add_zero] using flat v hv

theorem composite_trace {k N u A s d : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (odd : Odd k)
    (kp : 0 < k) (room : (u+A)*k ≤ N) (hit : hits k N H) (run : SingletonRun k u A H c)
    (sp : 0 < s) (sqrtBound : k ≤ s*(s+1)) (long : 2*s+1 ≤ A)
    (spread : k ≤ 4*(A-1)) (factor : d∣k) (d1 : 1 < d) (dA : d ≤ A) :
    ∀ i,i<A → c i+2*i=c 0 :=
  composite_trace_by_pairs odd kp room hit run (by omega)
    (by intro f tr i hi eq; exact flat_propagates tr sp sqrtBound long hi eq) spread factor d1 dA

theorem seed_from_traces {p A : ℕ} {H : Finset ℕ} (p3 : 3 ≤ p)
    (blocks : 3*A ≤ p-1) (hit : hits (p+2) (p*(p+1)+3) H) (budget : H.card ≤ p+1)
    (straight : ∀ {u : ℕ} {c : ℕ → ℕ},(u+A)*(p+2) ≤ p*(p+1)+3 →
      SingletonRun (p+2) u A H c → ∀ i,i<A → c i+2*i=c 0) :
    ∃ z,Chain H z p A := by
  let k:=p+2
  let R:=p-1
  let N:=p*(p+1)+3
  have Rk : R*k+5=N := by
    have id_:=congrArg (·*(p+2)) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    simp only [Nat.add_mul,Nat.one_mul] at id_
    dsimp only [R,k,N]; nlinarith only [id_]
  have space : (0+R)*k ≤ N := by rw [Nat.zero_add];omega
  have cheap : (window k 0 R H).card < R+3*1 := by
    have sub : window k 0 R H ⊆ H := inter_subset_left
    have cap:= (card_le_card sub).trans budget
    dsimp only [R] at *;omega
  obtain ⟨v,above,low⟩:=cheap_window (show 0 < k by dsimp [k];omega) hit space blocks cheap
  let u:=0+v*A
  have fit : (u+A)*k ≤ N := by
    have small:=Nat.mul_le_mul_right A (show v+1 ≤ 3 by omega)
    rw [Nat.succ_mul] at small
    apply (Nat.mul_le_mul_right k (show u+A ≤ R by dsimp only [u,R];omega)).trans
    omega
  change (window k u A H).card < A+1 at low
  have one:=exactly_one_rows (p:=k) (by dsimp [k];omega) hit fit (Nat.le_of_lt_succ low)
  obtain ⟨col,run⟩:=singleton_run_choice one
  refine ⟨u*k+col 0,?_⟩
  intro i hi
  have mem:=run_site run hi
  have slope:=straight fit run i hi
  have shape : (u+i)*k+col i=u*k+col 0+i*p := by
    rw [Nat.add_mul,show i*k=i*p+2*i by dsimp [k];ring]
    omega
  simpa only [shape] using mem

theorem initial_chain {p A s : ℕ} {H : Finset ℕ} (prime : p.Prime) (p3 : 3 ≤ p)
    (composite : ¬(p+2).Prime) (blocks : 3*A ≤ p-1) (s1 : 0 < s)
    (sqrtBound : p+2 ≤ s*(s+1)) (long : 2*s+1 ≤ A) (spread : p+2 ≤ 4*(A-1))
    (hit : hits (p+2) (p*(p+1)+3) H) (budget : H.card ≤ p+1) :
    ∃ z,Chain H z p A := by
  apply seed_from_traces p3 blocks hit budget
  intro u col fit run
  let k:=p+2
  have d:=Nat.minFac_sq_le_self (show 0 < k by dsimp [k];omega) composite
  have dA : k.minFac ≤ A := by
    by_contra! bad
    have excess:=Nat.mul_le_mul (show s+1 ≤ k.minFac by omega) (show s+1 ≤ k.minFac by omega)
    nlinarith only [d,excess,sqrtBound,show k=p+2 from rfl,Nat.zero_le s]
  have odd : Odd k := (prime.odd_of_ne_two (by omega)).add_even (by decide : Even 2)
  exact composite_trace odd (by dsimp [k];omega) fit hit run s1 sqrtBound long spread
    (Nat.minFac_dvd k) (Nat.minFac_prime (show k≠1 by dsimp [k];omega)).one_lt dA
#print axioms composite_trace
#print axioms initial_chain
end Erdos142Composite
