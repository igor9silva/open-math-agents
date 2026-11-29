import ExtensaoAposAPrimeiraGrade

/-! Two complete progression classes outside the forced initial holes suffice. -/
namespace Erdos142TwoRays
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142FirstHorizon Erdos142FirstExtension
open Erdos142MissingResidues Erdos142EvenGrid
set_option maxHeartbeats 1800000

private theorem cost {k m q u N : ℕ} (hk : 1 < k) (hm : 0 < m) (hq : 3 ≤ q) (hu : u ≤ 1)
    (div : q∣m) (room : u+(q-1)*m ≤ N) (rays : u+2+(k-1)*q ≤ N) {A : Set ℕ}
    (safe : A.IsAPOfLengthFree k) (holes : ∀ j,1 ≤ j → j < q → u+j*m∉A) :
    count A N+q+1 ≤ N := by
  let M := (Icc 1 (q-1)).image (fun j : ℕ => u+j*m)
  let B := Icc u (u+1)
  have fits : M⊆Icc 1 N := by
    intro x hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx
    obtain ⟨j1,jq⟩ := mem_Icc.mp hj
    change u+j*m=x at eq
    have pos := Nat.mul_pos j1 hm
    have bound := Nat.mul_le_mul_right m jq
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have outside : ∀ x∈M,x∉A := by
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact holes j (mem_Icc.mp hj).1 (by have z := (mem_Icc.mp hj).2; omega)
  have full : ∀ b∈B,b < q ∧ b+1+(k-1)*q ≤ N := by
    intro b hb
    obtain ⟨lo,hi⟩ := mem_Icc.mp hb
    exact ⟨by omega,by omega⟩
  have dis : ∀ b∈B,∀ x∈M,residue q x≠b := by
    intro b hb x hx same
    obtain ⟨low,high⟩ := mem_Icc.mp hb
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx
    change u+j*m=x at eq
    have xp := (mem_Icc.mp (fits hx)).1
    have base : x ≡ u [MOD q] := by
      have z : j*m ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div j)
      simpa only [eq,Nat.add_zero] using z.add_left u
    have shift := (Nat.mod_modEq (x-1) q).add_right 1
    change (x-1)%q=b at same
    rw [same,Nat.sub_add_cancel xp] at shift
    have merged := shift.trans base
    have e : u+(b+1-u)=b+1 := by omega
    have z : b+1-u ≡ 0 [MOD q] := Nat.ModEq.add_left_cancel' u (by simpa only [e,Nat.add_zero] using merged)
    have big := Nat.le_of_dvd (show 0 < b+1-u by omega) (Nat.modEq_zero_iff_dvd.mp z)
    omega
  have cap := count_with_forced hk (by omega) safe fits outside full dis
  have sz : M.card=q-1 := by
    dsimp [M]; rw [card_image_of_injOn]
    · simp
    · intro a _ b _ eq
      change u+a*m=u+b*m at eq
      exact Nat.eq_of_mul_eq_mul_right hm (by omega)
  have two : B.card=2 := by simp only [B,Nat.card_Icc]; omega
  omega

private theorem trim {k q N : ℕ} (hk : 1 < k) (fit : N ≤ q*k)
    (enough : q*k-q ≤ r k (q*k)) : N-q ≤ r k N := by
  have split := subadditive k N (q*k-N) hk
  have rest := Erdos142ScaleLoss.interval_cap k (q*k-N)
  rw [show N+(q*k-N)=q*k by omega] at split
  omega

theorem odd_failure {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m)
    (enough : q*m-q ≤ r m (q*m)) : firstFailure m=q*(m-1)+2 := by
  have old := odd_extension hm (by omega) div units
  apply le_antisymm _ (by omega)
  apply first_le hm
  intro A safe
  by_contra! perfect
  let N := q*(m-1)+2
  have qm := Nat.le_of_dvd (by omega : 0 < m) div
  have a := congrArg (·*m) (show q-1+1=q by omega)
  have b := congrArg (q*·) (show m-1+1=m by omega)
  simp only [Nat.add_mul,Nat.one_mul] at a
  simp only [Nat.mul_add,Nat.mul_one] at b
  have fits : (q-1)*m ≤ N := by dsimp [N]; omega
  have forced := Erdos142OddGrid.forced_multiples (by omega) (show 1 ≤ q by omega) qm units fits safe perfect
  have charged := cost (q:=q) (u:=0) (N:=N) (by omega) (by omega) hq (by decide) div (by simpa using fits)
    (by dsimp [N]; rw [Nat.mul_comm (m-1) q]; omega) safe (fun j lo hi => by simpa using forced j lo hi)
  have individual := trim (by omega : 1 < m) (show N ≤ q*m by dsimp [N]; omega) enough
  have equal := perfect N le_rfl
  omega

theorem even_failure {m q : ℕ} (hm : 1 < m) (hq : 3 ≤ q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m)
    (enough : q*(m+1)-q ≤ r (m+1) (q*(m+1))) : firstFailure (m+1)=q*m+3 := by
  have old := even_extension hm (by omega) div units
  apply le_antisymm _ (by omega)
  apply first_le (by omega)
  intro A safe
  by_contra! perfect
  let N := q*m+3
  have a := congrArg (·*m) (show q-1+1=q by omega)
  simp only [Nat.add_mul,Nat.one_mul] at a
  have fits : q*m ≤ N := by dsimp [N]; omega
  have forced := forced_markers hm (by omega) units fits safe perfect
  have charged := cost (q:=q) (u:=1) (N:=N) (show 1 < m+1 by omega) (by omega) hq (by decide) div
    (by dsimp [N]; omega) (by dsimp [N]; rw [Nat.mul_comm m q]; omega) safe forced
  have individual := trim (show 1 < m+1 by omega) (show N ≤ q*(m+1) by dsimp [N]; rw [Nat.mul_succ]; omega) enough
  have equal := perfect N le_rfl
  omega

#print axioms odd_failure
#print axioms even_failure
end Erdos142TwoRays
