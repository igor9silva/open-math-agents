import AtribuicaoAdaptativa
import PosicaoPelaColuna

/-! Finite transfer from adaptive divisibility covers to the first increase.
The analytic cover in 555tery's research log 9 is an input to this theorem.
It allows repeated residues and requires no bound on the divisor function. -/
namespace Erdos142Adaptive
open Finset Erdos142ColumnMatching Erdos142ColumnSites Erdos142PrimePlateau Erdos142FirstHorizon
set_option maxHeartbeats 2300000

theorem good_offset {p Q h j d a : ℕ} {g : ℕ → ℕ} (grp : Grouping p Q g) (hd : d∈steps p)
    (pj : j+2 ≤ p) (room : 2*h*Q ≤ p/2) (coef : a ≤ 2*h) :
    ∃ l,l ≤ p-1-j/d ∧ a*g d=l*d := by
  have lim := (Nat.mul_le_mul coef (grp.stretch d hd)).trans room
  have jd := Nat.div_le_div_left (a:=j) (mem_Icc.mp hd).1 (by decide)
  refine ⟨a*(g d/d),by omega,?_⟩
  rw [Nat.mul_assoc,Nat.div_mul_cancel (grp.multiple d hd)]

theorem finite_criterion {p Q h j E : ℕ} {g : ℕ → ℕ} (prime : p.Prime) (grp : Grouping p Q g)
    (pj : j+2 ≤ p) (hp : h < p) (room : 2*h*Q ≤ p/2)
    (size : 2*(2+(labels p g).card+E*Q) < j) (mix : Q*p^3 < (E+1)*(j/2)*h^2) :
    firstFailure p ≤ start p+j := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨S,f,t,sub,injF,setF,injT,setT⟩ := assign prime grp (by omega) hp size mix
  let T := unassigned p g S
  let a (s : ℕ) := if hs : s∈S then (setF s hs).2.choose else 0
  let l (d : ℕ) := if hd : d∈T then (setT d hd).2.choose else 0
  have groupCoef (s : ℕ) (hs : s∈S) : a s ≤ 2*h ∧ (f s:ZMod p) = -((a s:ZMod p)*s) := by
    simpa only [a,dif_pos hs,Nat.cast_one,mul_one] using (setF s hs).2.choose_spec.2
  have singleCoef (d : ℕ) (hd : d∈T) : l d ≤ p-1-j/d ∧ (t d:ZMod p) = -((l d:ZMod p)*d) := by
    simpa only [l,dif_pos hd] using (setT d hd).2.choose_spec.2
  let col : ℕ ⊕ ℕ → ℕ := Sum.elim f t
  let dist : ℕ ⊕ ℕ → ℕ := Sum.elim (fun s => a s*s) (fun d => l d*d)
  have sep {s d : ℕ} (hs : s∈S) (hd : d∈T) : f s≠t d := by
    intro eq;exact (mem_sdiff.mp (setT d hd).1).2 (mem_image.mpr ⟨s,hs,eq⟩)
  have inject : Set.InjOn col (S.disjSum T:Set (ℕ ⊕ ℕ)) := by
    intro x hx y hy eq
    cases x with
    | inl s =>
      have hs := inl_mem_disjSum.mp hx
      cases y with
      | inl v => exact congrArg Sum.inl (injF hs (inl_mem_disjSum.mp hy) eq)
      | inr d => exact False.elim (sep hs (inr_mem_disjSum.mp hy) eq)
    | inr d =>
      have hd := inr_mem_disjSum.mp hx
      cases y with
      | inl s => exact False.elim (sep (inl_mem_disjSum.mp hy) hd eq.symm)
      | inr e => exact congrArg Sum.inr (injT hd (inr_mem_disjSum.mp hy) eq)
  have fits {z d : ℕ} (lim : z≤p-1) (small : d<p) : z*d < start p :=
    (Nat.mul_le_mul_right d lim).trans_lt (Nat.mul_lt_mul_of_pos_left small (by have := prime.two_le;omega))
  apply mapped_exchange prime pj (by omega) (S.disjSum T) col dist inject
  · intro v hv
    cases v with
    | inl s =>
      have hs := inl_mem_disjSum.mp hv
      obtain ⟨d,hd,hs'⟩ := mem_image.mp (sub hs)
      obtain ⟨z,lim,zd⟩ := good_offset grp hd pj room (groupCoef s hs).1
      rw [hs'] at zd
      have bounds := mem_Icc.mp (setF s hs).1
      refine ⟨bounds.1,bounds.2,?_,?_⟩
      · change a s*s < start p
        rw [zd];exact fits (lim.trans (Nat.sub_le _ _)) (by have := (mem_Icc.mp hd).2;have := prime.pos;omega)
      · simpa only [col,dist,Sum.elim_inl,Nat.cast_mul] using (groupCoef s hs).2
    | inr d =>
      have hd := inr_mem_disjSum.mp hv
      have de := mem_Icc.mp (mem_filter.mp hd).1
      have bounds := mem_Icc.mp (mem_sdiff.mp (setT d hd).1).1
      refine ⟨bounds.1,bounds.2,fits ((singleCoef d hd).1.trans (Nat.sub_le _ _)) (by have := prime.pos;omega),?_⟩
      simpa only [col,dist,Sum.elim_inr,Nat.cast_mul] using (singleCoef d hd).2
  · intro d d1 dp
    have hd : d∈steps p := mem_Icc.mpr ⟨d1,by omega⟩
    by_cases belongs : g d∈S
    · obtain ⟨z,lim,zd⟩ := good_offset grp hd pj room (groupCoef (g d) belongs).1
      exact ⟨Sum.inl (g d),inl_mem_disjSum.mpr belongs,z,lim,zd⟩
    · have here : d∈T := mem_filter.mpr ⟨hd,belongs⟩
      exact ⟨Sum.inr d,inr_mem_disjSum.mpr here,l d,(singleCoef d here).1,rfl⟩

#print axioms finite_criterion
end Erdos142Adaptive
