import OrcamentoDeUmaFaixa

/-! Among disjoint equal windows, the total surplus above one hole per
row bounds how many windows can each have a prescribed extra cost. This
works inside any aligned interval, so that it can be applied twice. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2200000

theorem window_append (p v a b : ℕ) (H : Finset ℕ) :
    (window p v (a+b) H).card=(window p v a H).card+(window p (v+a) b H).card := by
  let L := window p v a H
  let R := window p (v+a) b H
  have eq : window p v (a+b) H=L∪R := by
    have past := Nat.mul_le_mul_right p (show v≤v+a by omega)
    have next := Nat.mul_le_mul_right p (show v+a≤v+(a+b) by omega)
    ext x
    simp only [L,R,window,mem_union,mem_inter,mem_Icc,Nat.add_assoc]
    constructor
    · rintro ⟨h,lo,hi⟩
      by_cases mid : x≤(v+a)*p
      · exact Or.inl ⟨h,lo,mid⟩
      · exact Or.inr ⟨h,by omega,hi⟩
    · rintro (⟨h,lo,hi⟩|⟨h,lo,hi⟩) <;> exact ⟨h,by omega,by omega⟩
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro x l r
    have low := (mem_Icc.mp (mem_inter.mp r).2).1
    have high := (mem_Icc.mp (mem_inter.mp l).2).2
    omega
  rw [eq,card_union_of_disjoint dis]

theorem window_minimum {p N v k : ℕ} {H : Finset ℕ} (pp : 0<p) (hit : hits p N H)
    (room : (v+k)*p≤N) : k ≤ (window p v k H).card := by
  have cost := packed_slice pp hit (v*p) k (by rwa [←Nat.add_mul])
  have eq : sliceH H (v*p) (v*p+k*p)=window p v k H := by
    ext x
    simp only [sliceH,window,mem_filter,mem_inter,mem_Icc,Nat.add_mul]
    constructor <;> rintro ⟨h,lo,hi⟩ <;> exact ⟨h,by omega,hi⟩
  rwa [eq] at cost

theorem cheap_window {p N v R k m s : ℕ} {H : Finset ℕ} (pp : 0<p) (hit : hits p N H)
    (room : (v+R)*p≤N) (blocks : m*k≤R) (cheap : (window p v R H).card<R+m*s) :
    ∃ t, t < m ∧ (window p (v+t*k) k H).card<k+s := by
  by_contra! no
  have initialCost (i : ℕ) (im : i ≤ m) : i*(k+s) ≤ (window p v (i*k) H).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have bound := no i (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,window_append]
      omega
  have pre := initialCost m le_rfl
  have end_ : v+m*k+(R-m*k)=v+R := by omega
  have rest := window_minimum pp hit (v:=v+m*k) (k:=R-m*k) (by rwa [end_])
  have total := window_append p v (m*k) (R-m*k) H
  rw [show m*k+(R-m*k)=R by omega] at total
  rw [Nat.mul_add] at pre
  omega

theorem exactly_one_rows {p N u A : ℕ} {H : Finset ℕ} (pp : 0<p) (hit : hits p N H)
    (room : (u+A)*p≤N) (cheap : (window p u A H).card≤A) :
    ∀ i,i<A → (rowHoles p (u+i) H).card=1 := by
  intro i hi
  have fit {x : ℕ} (small : x≤u+A) := (Nat.mul_le_mul_right p small).trans room
  have positive := window_minimum (v:=u+i) (k:=1) pp hit (fit (by omega))
  have initialCost := window_minimum (v:=u) (k:=i) pp hit (fit (by omega))
  have suffix := window_minimum (v:=u+i+1) (k:=A-i-1) pp hit (fit (by omega))
  have eq := window_append p u i (1+(A-i-1)) H
  rw [show i+(1+(A-i-1))=A by omega,window_append p (u+i) 1] at eq
  unfold rowHoles
  omega

#print axioms cheap_window
#print axioms exactly_one_rows
end Erdos142PrimeRigidity
