import FormulaMistaPorDivisoresLocais

/-! An exact strip for each long progression length lying in a short
initial segment of a prime gap. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142Composite Erdos142MixedPlateau Erdos142Seven
set_option maxHeartbeats 1700000

def composite_run (p m : ℕ) := ∀ v,p < v → v ≤ p+m → ¬v.Prime

theorem cover_by_sqrt {p m : ℕ} (pr : p.Prime) (run : composite_run p m) :
    CoveredAbove p (p+m) (p+m).sqrt := by
  intro v pv vk
  have vp:=pr.pos
  have sq:=Nat.minFac_sq_le_self (by omega : 0 < v) (run v pv vk)
  exact ⟨v.minFac,(Nat.minFac_prime (by omega)).two_le,Nat.le_sqrt'.mpr (sq.trans vk),Nat.minFac_dvd v⟩

theorem sqrt_fee {p m c : ℕ} (m2 : 2 ≤ m) (room : 3*m ≤ (p+m).sqrt) :
    Enough p m (p+m).sqrt c := by
  let d:=(p+m).sqrt
  have d1 : 1 ≤ d := by dsimp only [d];omega
  have pay:=(Nat.mul_le_mul_right d room).trans (Nat.sqrt_le (p+m))
  change 3*m*d ≤ p+m at pay
  have one:=Nat.mul_le_mul_left m d1
  rw [Nat.mul_one] at one
  right;change m*(2*d+1) ≤ p+m ∧ m*(3*d+1) < p+m+2*m
  constructor <;> nlinarith only [pay,one,m2]

/-- A step at least p is too long for the last colorable interval if
c≤k−2 and p>2m−2. This allows c to exceed the stride. -/
theorem large_steps_do_not_fit {p m c e : ℕ} (mp : 2*m ≤ p+1) (m2 : 2 ≤ m)
    (cp : c+2 ≤ p+m) (fits : 1+(p+m-1)*e ≤ c*p+2*m-1) : e < p := by
  by_contra! big
  have many:=Nat.mul_le_mul_right p (show c+1 ≤ p+m-1 by omega)
  rw [Nat.succ_mul] at many
  have longer:=Nat.mul_le_mul_left (p+m-1) big
  omega

theorem prime_gap_row_with {p m d c : ℕ} (pr : p.Prime) (m2 : 2 ≤ m) (mp : 2*m ≤ p+1)
    (d2 : 2 ≤ d) (dc : d < c) (cp : c+2 ≤ p+m) (cover : CoveredAbove p (p+m) d)
    (enough : Enough p m d c) :
    w₂ (p+m) c=c*p+2*m ∧ ∀ H : Finset ℕ,H⊆Icc 1 (c*p+2*m-1) →
      hits (p+m) (c*p+2*m-1) H → H.card < c → H=regularSites p m c := by
  have valid:=regular_valid_for_steps (s:=p) (c:=c) m2 (by omega) (by omega) (by
    intro e ep _ fits
    exact (Nat.coprime_of_lt_prime ep.ne' (large_steps_do_not_fit mp m2 cp fits) pr).symm)
  obtain ⟨box,sz,met⟩:=valid
  have lo:=mixed_gt_of_hit (by omega : 1 < p+m) box met (by omega : (regularSites p m c).card < c)
  have high:=exact_mixed_upper pr.pos m2 d2 dc cover enough
  refine ⟨by omega,?_⟩
  intro H fit hit few
  have bound:=Nat.le_mul_of_pos_right c pr.pos
  apply restrict_cost (by omega) (by omega) sz _ _ fit hit few
  · refine ⟨1,mem_Icc.mpr ⟨by decide,by omega⟩,?_⟩
    intro bad;obtain ⟨i,_,eq⟩:=mem_image.mp bad;omega
  · intro F inF hF qF
    exact (full_support (by omega : 0 < p+m) d2 dc cover enough (by omega) inF hF qF).subset

theorem prime_gap_row {p m c : ℕ} (pr : p.Prime) (m2 : 2 ≤ m) (run : composite_run p m)
    (room : 3*m ≤ (p+m).sqrt) (dc : (p+m).sqrt < c) (cp : c+2 ≤ p+m) :
    w₂ (p+m) c=c*p+2*m ∧ ∀ H : Finset ℕ,H⊆Icc 1 (c*p+2*m-1) →
      hits (p+m) (c*p+2*m-1) H → H.card < c → H=regularSites p m c := by
  have sq:=Nat.sqrt_le (p+m)
  have left_:=Nat.mul_le_mul room room
  have mp : 2*m ≤ p+1 := by nlinarith only [left_,sq,m2,Nat.mul_le_mul_left m m2]
  exact prime_gap_row_with pr m2 mp (by omega) dc cp (cover_by_sqrt pr run) (sqrt_fee m2 room)

theorem formula_between_thresholds {k p h first last_ n : ℕ} (k2 : 1 < k) (pp : 0 < p)
    (row : ∀ c,first ≤ c → c ≤ last_ → w₂ k c=c*p+h)
    (start : first*p+h ≤ n) (finish : n < last_*p+h) :
    r k n=n-(n-h)/p := by
  let c:=(n-h)/p
  have c0 : first ≤ c := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have cl : c < last_ := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
  have bn:=Nat.div_mul_le_self (n-h) p
  have upper : n-h < (c+1)*p := (Nat.div_lt_iff_lt_mul pp).mp (by change c < c+1;omega)
  have atc:=row c c0 cl.le
  have next:=row (c+1) (by omega) (by omega)
  have low:=(threshold (k:=k) (c:=c) (n:=n) k2).mp (by change w₂ k c ≤ n;change c*p ≤ n-h at bn;omega)
  have hi : holes k n < c+1 := by
    by_contra! wrong
    have:=(threshold k2).mpr wrong
    omega
  have cap:=Erdos142ScaleLoss.interval_cap k n
  unfold holes at low hi
  change r k n=n-c;omega

theorem prime_gap_profile {p m n : ℕ} (pr : p.Prime) (m2 : 2 ≤ m) (run : composite_run p m)
    (room : 3*m ≤ (p+m).sqrt) (left_ : ((p+m).sqrt+1)*p+2*m ≤ n)
    (right_ : n < (p+m-2)*p+2*m) : r (p+m) n=n-(n-2*m)/p := by
  exact formula_between_thresholds (by omega) pr.pos (fun c lo hi =>
    (prime_gap_row (c:=c) pr m2 run room (by omega) (by omega)).1) left_ right_

#print axioms prime_gap_row
#print axioms prime_gap_profile
end Erdos142OrderedSites
