import PassosEntreDuasFaixas

/-! A full band of holes gives a simultaneous, residue-preserving matching
for each step, including composite steps. Each retained site of its column
gets its own disjoint progression directed towards a reference hole. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2100000

def columnSites (p c N : ℕ) := (Icc 1 N).filter (fun x => x%p=c%p)
def retained (p c N : ℕ) (H : Finset ℕ) := columnSites p c N \ H

theorem column_separation {p d x z : ℕ} (cop : p.Coprime d) (lt : x < z)
    (col : x ≡ z [MOD p]) (res : x ≡ z [MOD d]) : x+p*d ≤ z := by
  have div := cop.mul_dvd_of_dvd_of_dvd col.dvd' res.dvd'
  have sep := Nat.le_of_dvd (show 0 < z-x by omega) div;omega

theorem band_matching {p N c u A d : ℕ} {H : Finset ℕ} (prime : p.Prime) (dp : 0 < d) (dq : d < p)
    (long : d ≤ A) (fit : H ⊆ Icc 1 N) (hit : hits p N H)
    (band : ∀ i,i < A → (u+i)*p+c∈H) :
    ∃ f : ℕ → ℕ,Set.InjOn f (retained p c N H:Set ℕ) ∧
      ∀ x∈retained p c N H,f x∈away p c H ∧ f x ≡ x [MOD d] := by
  classical
  let cop := prime.coprime_iff_not_dvd.mpr (fun h => dq.not_ge (Nat.le_of_dvd dp h))
  have ref (r : ℕ) : ∃ z,z∈H ∧ z%p=c%p ∧ z ≡ r [MOD d] := by
    obtain ⟨i,id_,h⟩ := shift_representative prime dp dq (u*p+c) r
    refine ⟨(u+i)*p+c,band _ (id_.trans_le long),by simp [Nat.add_mod],?_⟩
    simpa only [show (u+i)*p+c=i*p+(u*p+c) by ring] using h
  let anchor (r : ℕ) := (ref r).choose
  have anchorSpec (r : ℕ) : anchor r∈H ∧ anchor r%p=c%p ∧ anchor r ≡ r [MOD d] := (ref r).choose_spec
  let D := (p-1)*d
  have wrap : D+d=p*d := by dsimp only [D];rw [←Nat.succ_mul,show (p-1).succ=p by have := prime.pos;omega]
  have witness (x : ℕ) (hx : x∈retained p c N H) :
      ∃ y,y∈away p c H ∧ y ≡ x [MOD d] ∧ x ≤ y+D ∧ y ≤ x+D ∧
        (if x < anchor (x%d) then x ≤ y ∧ y < anchor (x%d) else anchor (x%d) < y ∧ y ≤ x) := by
    let z := anchor (x%d)
    obtain ⟨hz,zc,zr⟩ := anchorSpec (x%d)
    obtain ⟨mem,kept⟩ := mem_sdiff.mp hx
    obtain ⟨inside,xc⟩ := mem_filter.mp mem
    obtain ⟨x1,xN⟩ := mem_Icc.mp inside
    have zN := mem_Icc.mp (fit hz)
    have cp : x ≡ z [MOD p] := xc.trans zc.symm
    have dd : x ≡ z [MOD d] := by change x%d=z%d;change z%d=(x%d)%d at zr;simpa using zr.symm
    have xz : x ≠ z := fun e => kept (e ▸ hz)
    let a := if x<z then x else x-D
    have shape : (x < z ∧ a=x ∧ a+D < z) ∨ (z < x ∧ a+D=x ∧ z<a) := by
      by_cases left_ : x < z
      · have sep := column_separation cop left_ cp dd
        exact Or.inl ⟨left_,if_pos left_,by dsimp only [a];rw [if_pos left_];omega⟩
      · have sep := column_separation cop (show z < x by omega) cp.symm dd.symm
        right;refine ⟨by omega,?_,?_⟩ <;> dsimp only [a] <;> rw [if_neg left_] <;> omega
    have ok : valid p N (a,d) := by
      change 1 ≤ a ∧ 0 < d ∧ a+D ≤ N
      change 1 ≤ z ∧ z ≤ N at zN
      rcases shape with h|h <;> exact ⟨by omega,dp,by omega⟩
    obtain ⟨i,ip,memY⟩ := hit _ ok
    let y := a+i*d
    have hy : y∈H := memY
    have reach := Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
    change i*d ≤ D at reach
    have near : a ≤ y ∧ y ≤ a+D := by dsimp only [y];omega
    have res : y ≡ x [MOD d] := by
      rcases shape with h|h
      · change (a+i*d)%d=x%d;rw [h.2.1];simp [Nat.add_mod]
      · change (a+i*d)%d=x%d;rw [←h.2.1];dsimp only [D];simp [Nat.add_mod]
    have range_ : x ≤ y+D ∧ y ≤ x+D := by rcases shape with h|h <;> omega
    have outside : y%p ≠ c%p := by
      intro h
      have same : y ≡ x [MOD p] := h.trans xc.symm
      rcases lt_trichotomy y x with lt|eq|gt
      · have := column_separation cop lt same res;omega
      · exact kept (eq ▸ hy)
      · have := column_separation cop gt same.symm res.symm;omega
    refine ⟨y,mem_filter.mpr ⟨hy,outside⟩,res,range_.1,range_.2,?_⟩
    change if x<z then _ else _
    rcases shape with h|h
    · rw [if_pos h.1];omega
    · rw [if_neg (show ¬x<z by omega)];omega
  let f (x : ℕ) := if hx : x∈retained p c N H then (witness x hx).choose else 0
  have spec {x : ℕ} (hx : x∈retained p c N H) := show _ from (witness x hx).choose_spec
  refine ⟨f,?_,?_⟩
  · intro x hx v hv eq
    by_contra ne
    have sx := spec hx;have sv := spec hv
    have fx : f x=(witness x hx).choose := dif_pos hx
    have fv : f v=(witness v hv).choose := dif_pos hv
    rw [←fx] at sx;rw [←fv,←eq] at sv
    have dEq := sx.2.1.symm.trans sv.2.1
    have cx := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have cv := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have cEq : x ≡ v [MOD p] := cx.trans cv.symm
    change x%d=v%d at dEq
    obtain ⟨_,_,xx,xy,dx⟩ := sx
    obtain ⟨_,_,vv,vy,dv⟩ := sv
    rw [←dEq] at dv
    let z := anchor (x%d)
    change if x<z then _ else _ at dx
    change if v<z then _ else _ at dv
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := column_separation cop lt cEq dEq
      split at dx <;> split at dv <;> omega
    · have := column_separation cop gt cEq.symm (Eq.symm dEq)
      split at dx <;> split at dv <;> omega
  · intro x hx;dsimp only [f];rw [dif_pos hx];exact ⟨(spec hx).1,(spec hx).2.1⟩

#print axioms band_matching
end Erdos142PrimeRigidity
