import FormulaMistaPorDivisoresLocais
import UmaSobra7Cores7
import UmaSobra13Cores10
import UmaSobra13Cores11
import UmaSobra13Cores12
import UmaSobra13Cores13
import UmaSobra23Cores15
import UmaSobra23Cores16
import UmaSobra23Cores17
import UmaSobra23Cores18
import UmaSobra23Cores19
import UmaSobra23Cores20
import UmaSobra23Cores21
import UmaSobra23Cores22
import UmaSobra23Cores23

/-! The complete range above the least prime factor for a two-step
displacement from a prime. Only fourteen small parameter pairs need
finite replay. All other cases use disjoint residue obstructions. -/
namespace Erdos142NearDiagonal
open Finset Erdos142MissingSites Erdos142MixedPlateau Erdos142OrderedSites
set_option maxHeartbeats 2400000

private theorem cover_two {p : ℕ} (odd : Odd p) : CoveredAbove p (p+2) (p+2).minFac := by
  intro v lo hi
  have d2:=(Nat.minFac_prime (show p+2≠1 by omega)).two_le
  by_cases top : v=p+2
  · subst v;exact ⟨_,d2,le_rfl,Nat.minFac_dvd _⟩
  · obtain ⟨z,h⟩:=odd;exact ⟨2,le_rfl,d2,z+1,by omega⟩

private theorem large_two {p c : ℕ} (high : 29 ≤ p) (comp : ¬(p+2).Prime) : Enough p 2 (p+2).minFac c := by
  let d:=(p+2).minFac
  have square:=Nat.minFac_sq_le_self (show 0 < p+2 by omega) comp
  rw [pow_two] at square
  change d*d ≤ p+2 at square
  have bound : 6*d ≤ p+2 := by
    by_cases small : d ≤ 5
    · omega
    · exact (Nat.mul_le_mul_right d (show 6 ≤ d by omega)).trans square
  right;change 2*(2*d+1) ≤ p+2 ∧ 2*(3*d+1) < p+2+2*2;constructor <;> omega

private def Both (p c : ℕ) := w₂ (p+2) c=c*p+4 ∧ ∀ H : Finset ℕ,
  H⊆Icc 1 (c*p+3) → hits (p+2) (c*p+3) H → H.card=c-1 → H⊆column p c

private theorem ordinary {p c : ℕ} (pr : p.Prime) (odd : Odd p) (dc : (p+2).minFac < c)
    (cp : c ≤ p) (pay : Enough p 2 (p+2).minFac c) : Both p c := by
  have d2:=(Nat.minFac_prime (show p+2≠1 by omega)).two_le
  have units (e : ℕ) (ep : 0 < e) (ec : e < c) : e.Coprime p :=
    (Nat.coprime_of_lt_prime ep.ne' (ec.trans_le cp) pr).symm
  refine ⟨exact_mixed (by decide : 2 ≤ 2) pr.two_le d2 dc (cover_two odd) units pay,?_⟩
  intro H fit hit size
  have fixed_:=full_support (s:=p) (m:=2) (by omega) d2 dc (cover_two odd) pay
    (show c*p+3+1=c*p+2*2 by omega) fit hit size
  exact fixed_.subset

theorem colors_through_prime {p c : ℕ} (pr : p.Prime) (odd : Odd p) (comp : ¬(p+2).Prime)
    (dc : (p+2).minFac < c) (cp : c ≤ p) : w₂ (p+2) c=c*p+4 ∧
    ∀ H : Finset ℕ,H⊆Icc 1 (c*p+3) → hits (p+2) (c*p+3) H → H.card<c → H=column p c := by
  have d2:=(Nat.minFac_prime (show p+2≠1 by omega)).two_le
  have result : Both p c := by
    by_cases enough : Enough p 2 (p+2).minFac c
    · exact ordinary pr odd dc cp enough
    have low : p < 29 := by by_contra! hi;exact enough (large_two hi comp)
    have small : p=7 ∨ p=13 ∨ p=23 := by
      have table : ∀ x : Fin 29,x.val.Prime → ¬(x.val+2).Prime →
        (∀ c : Fin 29,c.val ≤ x.val → ¬Enough x.val 2 (x.val+2).minFac c.val →
          x.val=7 ∨ x.val=13 ∨ x.val=23) := by
        unfold Enough;decide +kernel
      exact table ⟨p,low⟩ pr comp ⟨c,by omega⟩ cp enough
    rcases small with h|h|h
    · subst p
      have low_ : 7 ≤ c := by
        by_contra! small;exact enough (Or.inl (by omega))
      interval_cases c
      · exact ⟨UmaSobra7Cores7.mixed,fun _ => UmaSobra7Cores7.unique_support⟩
    · subst p
      have low_ : 10 ≤ c := by
        by_contra! small;exact enough (Or.inl (by omega))
      interval_cases c
      · exact ⟨UmaSobra13Cores10.mixed,fun _ => UmaSobra13Cores10.unique_support⟩
      · exact ⟨UmaSobra13Cores11.mixed,fun _ => UmaSobra13Cores11.unique_support⟩
      · exact ⟨UmaSobra13Cores12.mixed,fun _ => UmaSobra13Cores12.unique_support⟩
      · exact ⟨UmaSobra13Cores13.mixed,fun _ => UmaSobra13Cores13.unique_support⟩
    · subst p
      have low_ : 15 ≤ c := by
        by_contra! small;exact enough (Or.inl (by omega))
      interval_cases c
      · exact ⟨UmaSobra23Cores15.mixed,fun _ => UmaSobra23Cores15.unique_support⟩
      · exact ⟨UmaSobra23Cores16.mixed,fun _ => UmaSobra23Cores16.unique_support⟩
      · exact ⟨UmaSobra23Cores17.mixed,fun _ => UmaSobra23Cores17.unique_support⟩
      · exact ⟨UmaSobra23Cores18.mixed,fun _ => UmaSobra23Cores18.unique_support⟩
      · exact ⟨UmaSobra23Cores19.mixed,fun _ => UmaSobra23Cores19.unique_support⟩
      · exact ⟨UmaSobra23Cores20.mixed,fun _ => UmaSobra23Cores20.unique_support⟩
      · exact ⟨UmaSobra23Cores21.mixed,fun _ => UmaSobra23Cores21.unique_support⟩
      · exact ⟨UmaSobra23Cores22.mixed,fun _ => UmaSobra23Cores22.unique_support⟩
      · exact ⟨UmaSobra23Cores23.mixed,fun _ => UmaSobra23Cores23.unique_support⟩
  refine ⟨result.1,?_⟩
  intro H fit hit few
  have valid:=column_valid pr (by omega) (by omega) cp
  have cp_:=Nat.le_mul_of_pos_right c pr.pos
  apply restrict_cost (by omega) (by omega) valid.2.1 _ result.2 fit hit few
  refine ⟨1,mem_Icc.mpr ⟨by decide,by omega⟩,?_⟩
  intro m;obtain ⟨i,_,eq⟩:=mem_image.mp m;omega

#print axioms colors_through_prime
end Erdos142NearDiagonal
