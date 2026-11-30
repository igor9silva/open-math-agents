import CustoDeUmaColisaoLocal

/-! Disjoint local residue obstructions pay for all omitted sites.
The threshold on the long color is expressed in terms of the largest
divisor needed to rule out the spacings just above the proposed stride. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites
set_option maxHeartbeats 2200000

private theorem core_cost {s m n c l r : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < s+m) (hit : hits (s+m) n H)
    (room : l+2 ≤ r) (rc : r ≤ c)
    (short : ∀ j,l < j → j+1 < r → y (j+1) ≤ y j+s) :
    deficit (s+m) y l+m*(r-l) ≤ deficit (s+m) y r+m*2 := by
  let k:=s+m
  let D:=deficit k y
  have inner (i : ℕ) (li : l+1 ≤ i) (ir : i < r-1) : D i+m ≤ D (i+1) := by
    have a:=deficit_eq h kp hit (i:=i) (by omega)
    have b:=deficit_eq h kp hit (i:=i+1) (by omega)
    change D i+y i=k*i at a
    change D (i+1)+y (i+1)=k*(i+1) at b
    have bound:=short i (by omega) (by omega)
    rw [Nat.mul_succ] at b
    dsimp only [k] at a b;omega
  have mid:=accumulate (a:=l+1) (b:=r-1) (by omega) inner
  have left_:=deficit_mono h kp hit (a:=l) (b:=l+1) (by omega) (by omega)
  have right_:=deficit_mono h kp hit (a:=r-1) (b:=r) (by omega) rc
  change D l ≤ D (l+1) at left_
  change D (r-1) ≤ D r at right_
  change D l+m*(r-l) ≤ D r+m*2
  rw [show r-l=(r-1-(l+1))+2 by omega,Nat.mul_add,Nat.mul_comm m (r-1-(l+1))]
  omega

/-- Every interval of hole indices carries at least m units of deficit per
gap up to a boundary allowance m*d. A bad internal spacing pays k at once,
and leaves two intervals to which the same statement applies. -/
theorem interval_cost {s m d n c : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < s+m) (hit : hits (s+m) n H) (cover : CoveredAbove s (s+m) d)
    (d2 : 2 ≤ d) (fee : m*(2*d+1) ≤ s+m)
    (l r : ℕ) (lr : l ≤ r) (rc : r ≤ c) :
    deficit (s+m) y l+m*(r-l) ≤ deficit (s+m) y r+m*d := by
  let k:=s+m
  let D:=deficit k y
  change D l+m*(r-l) ≤ D r+m*d
  by_cases room : l+d+1 ≤ r
  · by_cases short : ∀ j,l < j → j+1 < r → y (j+1) ≤ y j+s
    · have pay:=core_cost h kp hit (by omega : l+2 ≤ r) rc short
      exact pay.trans (Nat.add_le_add_left (Nat.mul_le_mul_left m d2) _)
    · push Not at short
      obtain ⟨j,lj,jr,bad⟩:=short
      obtain ⟨a,b,la,br,wid,ab,cost⟩:=local_charge h kp hit cover room rc lj jr bad
      have left_:=interval_cost h kp hit cover d2 fee l a la (by omega)
      have right_:=interval_cost h kp hit cover d2 fee b r br rc
      change D l+m*(a-l) ≤ D a+m*d at left_
      change D b+m*(r-b) ≤ D r+m*d at right_
      change D a+k ≤ D b at cost
      have width:=Nat.mul_le_mul_left m (show b-a ≤ d+1 by omega)
      rw [Nat.mul_succ] at width
      have pay : m*d+m*d+m ≤ k := by convert fee using 1; ring
      rw [show r-l=(a-l)+(b-a)+(r-b) by omega,Nat.mul_add,Nat.mul_add]
      omega
  · have mono:=deficit_mono h kp hit lr rc
    exact Nat.add_le_add mono (Nat.mul_le_mul_left m (by omega))
termination_by r-l
decreasing_by all_goals omega

/-- At full extremal length, every interior spacing is at most s.
The first alternative recovers the earlier total-deficit argument.
The second alternative depends only on s,m,d. -/
theorem every_gap_short {s m d n c : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < s+m) (hit : hits (s+m) n H) (cover : CoveredAbove s (s+m) d)
    (d2 : 2 ≤ d) (dc : d < c) (end_ : c*s+2*m ≤ n+1)
    (enough : m*c < s+m+2*m ∨ (m*(2*d+1) ≤ s+m ∧ m*(3*d+1) < (s+m)+2*m)) :
    ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+s := by
  let k:=s+m
  let D:=deficit k y
  have D0 : D 0=0 := by simp [D,deficit]
  have total:=deficit_eq h kp hit (i:=c) le_rfl
  rw [h.last_,Nat.add_mul,Nat.mul_comm s c] at total
  change D c+(n+1)=c*s+m*c at total
  intro j j1 jc
  by_contra! bad
  obtain ⟨a,b,_,bc,width,ab,cost⟩:=local_charge h kp hit cover (l:=0) (r:=c) (j:=j)
    (by omega) le_rfl j1 jc bad
  change D a+k ≤ D b at cost
  rcases enough with thin|⟨fee,more⟩
  · have tail:=deficit_mono h kp hit bc le_rfl
    change D b ≤ D c at tail
    change m*c < k+2*m at thin
    omega
  · have left_:=interval_cost h kp hit cover d2 fee 0 a (Nat.zero_le _) (by omega)
    have right_:=interval_cost h kp hit cover d2 fee b c bc le_rfl
    change D 0+m*(a-0) ≤ D a+m*d at left_
    rw [D0,Nat.zero_add,Nat.sub_zero] at left_
    change D b+m*(c-b) ≤ D c+m*d at right_
    have wid:=Nat.mul_le_mul_left m (show b-a ≤ d+1 by omega)
    rw [Nat.mul_succ] at wid
    have extra : m*d+m*d+m*d+m < k+2*m := by convert more using 1; ring
    have split_:=congrArg (m*·) (show c=a+(b-a)+(c-b) by omega)
    rw [Nat.mul_add,Nat.mul_add] at split_
    omega

theorem length_cap {s m n c : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < s+m) (hit : hits (s+m) n H) (lo : 2 ≤ c)
    (short : ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+s) : n+1 ≤ c*s+2*m := by
  have first:=unit_gap h kp hit (j:=0) (by omega)
  rw [h.first,Nat.zero_add] at first
  have mid:=advance (a:=1) (b:=c-1) (s:=s) (by omega) (fun j j1 jc => short j (by omega) (by omega))
  have last_:=unit_gap h kp hit (j:=c-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c by omega),h.last_] at last_
  have split_:=congrArg (·*s) (show c=(c-1-1)+1+1 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at split_
  omega

/-- Saturating the endpoint lengths and all the interior spacings fixes
every hole at m+i*s for 1≤i<c. -/
theorem fixed_positions {s m n c : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < s+m) (hit : hits (s+m) n H)
    (end_ : n+1=c*s+2*m)
    (short : ∀ j,0 < j → j+1 < c → y (j+1) ≤ y j+s) :
    ∀ i,0 < i → i < c → y i=m+i*s := by
  intro i i1 ic
  have begin_:=unit_gap h kp hit (j:=0) (by omega)
  rw [h.first,Nat.zero_add] at begin_
  have first:=advance (a:=1) (b:=i) (s:=s) (by omega)
    (fun j one ji => short j (by omega) (by omega))
  have last_:=advance (a:=i) (b:=c-1) (s:=s) (by omega)
    (fun j ij jc => short j (by omega) (by omega))
  have terminal:=unit_gap h kp hit (j:=c-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c by omega),h.last_,end_] at terminal
  have cut:=congrArg (·*s) (show c=i+(c-1-i)+1 by omega)
  have cut':=congrArg (·*s) (show i=i-1+1 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at cut cut'
  omega

#print axioms interval_cost
#print axioms every_gap_short
#print axioms fixed_positions
end Erdos142OrderedSites
