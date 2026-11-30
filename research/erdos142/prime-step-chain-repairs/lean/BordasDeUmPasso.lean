import Mathlib

/-! All length-p arithmetic windows of one step in [0,p*d+t), for t≤p*d.
Every residue line requires either a central hit or an ordered pair of hits
in the two fringes. The right fringe is compared after subtracting p*d. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2000000

def HitsStep (p d N : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a,a+(p-1)*d<N → ∃ i<p,a+i*d∈H

def Centered (p d t : ℕ) (H : Finset ℕ) (c : ℕ) : Prop :=
  ∃ z∈H,z%d=c ∧ t≤z ∧ z<p*d

def Paired (p d t : ℕ) (H : Finset ℕ) (c : ℕ) : Prop :=
  ∃ x∈H,∃ y∈H,x<t ∧ p*d≤y ∧ y<p*d+t ∧ x%d=c ∧ y%d=c ∧ y≤p*d+x

private theorem next_period {d a b : ℕ} (eq : a%d=b%d) (lt : a<b) : a+d≤b := by
  obtain ⟨k,hk⟩:=(Nat.modEq_iff_dvd' lt.le).mp eq
  have hkpos : 1≤k := by
    by_contra! h
    have zero : k=0 := by omega
    rw [zero,Nat.mul_zero] at hk
    omega
  have val:=Nat.mul_le_mul_left d hkpos
  simp only [Nat.mul_one] at val
  omega

private theorem index_of_range {p d a z : ℕ} (lo : a≤z) (hi : z<a+p*d)
    (eq : a%d=z%d) : ∃ i<p,z=a+i*d := by
  obtain ⟨i,hi'⟩:=(Nat.modEq_iff_dvd' lo).mp eq
  rw [Nat.mul_comm d i] at hi'
  refine ⟨i,?_,by omega⟩
  by_contra! h
  have := Nat.mul_le_mul_right d h
  omega

theorem step_iff {p d t : ℕ} (hp : 0<p) (hd : 0<d) (overlap : t≤p*d) (H : Finset ℕ) :
    HitsStep p d (p*d+t) H ↔ ∀ c<d,Centered p d t H c ∨ Paired p d t H c := by
  classical
  have width : (p-1)*d+d=p*d := by
    conv_rhs => rw [show p=(p-1)+1 by omega,Nat.add_mul,Nat.one_mul]
  have below {i : ℕ} (hi : i<p) : i*d≤(p-1)*d := Nat.mul_le_mul_right d (by omega)
  constructor
  · intro hits c hc
    by_cases central : Centered p d t H c
    · exact Or.inl central
    right
    let L:=H.filter (fun x => x<t ∧ x%d=c)
    have first_:=hits c (by omega)
    obtain ⟨i,hi,mark⟩:=first_
    have rem : (c+i*d)%d=c := by simp [Nat.add_mod,Nat.mod_eq_of_lt hc]
    have left : c+i*d<t := by
      by_contra! fail
      exact central ⟨_,mark,rem,fail,by have := below hi;omega⟩
    have nonempty : L.Nonempty:=⟨_,mem_filter.mpr ⟨mark,left,rem⟩⟩
    let x:=L.max' nonempty
    have mem:=mem_filter.mp (max'_mem L nonempty)
    change x∈H ∧ x<t ∧ x%d=c at mem
    obtain ⟨j,hj,hit⟩:=hits (x+d) (by omega)
    let y:=x+d+j*d
    have yr : y%d=c := by simp only [y,Nat.add_mul_mod_self_right,Nat.add_mod_right];exact mem.2.2
    have lo : p*d≤y := by
      by_contra! small
      by_cases early : y<t
      · have hmax : y≤x:=le_max' L y (mem_filter.mpr ⟨hit,early,yr⟩)
        dsimp [y] at hmax;omega
      · exact central ⟨y,hit,yr,by omega,small⟩
    have bound := below hj
    exact ⟨x,mem.1,y,hit,mem.2.1,lo,by dsimp [y];omega,mem.2.2,yr,by dsimp [y];omega⟩
  · intro lines a inside
    have after_ {z : ℕ} (mid : t≤z) (eq : z%d=a%d) : a≤z := by
      by_contra! before
      have := next_period eq before
      omega
    have use_ {z : ℕ} (hz : z∈H) (rem : z%d=a%d) (lo : a≤z) (hi : z<a+p*d) :
        ∃ i<p,a+i*d∈H := by
      obtain ⟨i,ib,eq⟩:=index_of_range lo hi rem.symm
      exact ⟨i,ib,eq ▸ hz⟩
    rcases lines (a%d) (Nat.mod_lt _ hd) with ⟨z,mem,rem,lo,hi⟩|⟨x,hx,y,hy,l,r,_,xr,yr,ord⟩
    · exact use_ mem rem (after_ lo rem) (by omega)
    · by_cases ax : a≤x
      · exact use_ hx xr ax (by omega)
      · exact use_ hy yr (after_ (by omega) yr) (by omega)

#print axioms step_iff
end Erdos142StepFringes
