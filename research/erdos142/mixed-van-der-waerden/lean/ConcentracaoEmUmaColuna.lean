import LinhasDeUmaUnicaAusencia
import PassosEntreDuasFaixas
import AusenciasPorLinha

/-! Concentration with sparse exceptional rows. At a cut, fill the missing
sites of the right-hand candidate column temporarily. This costs one extra
hole per missing row and makes the exact two-band lemma applicable. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2100000

theorem split_first_exception {p u v : ℕ} {H : Finset ℕ} (pos : (exceptions p H u v).Nonempty) :
    ∃ m,u ≤ m ∧ m < v ∧ (∀ i,u ≤ i → i < m → (rowHoles p i H).card=1) ∧
      (exceptions p H (m+1) v).card < (exceptions p H u v).card := by
  let E := exceptions p H u v
  let m := E.min' pos
  have first : m∈E := min'_mem ..
  obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp first).1
  refine ⟨m,lo,hi,?_,?_⟩
  · intro i ui im;by_contra bad
    have belongs : i∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨ui,by omega⟩,bad⟩
    have le := min'_le E i belongs;change m ≤ i at le;omega
  · have smaller : exceptions p H (m+1) v ⊆ E.erase m := by
      intro i mem;obtain ⟨ins,bad⟩ := mem_filter.mp mem;obtain ⟨low,up⟩ := mem_Ico.mp ins
      exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,up⟩,bad⟩⟩
    exact (card_le_card smaller).trans_lt (card_erase_lt_of_mem first)

/-- A uniform upper bound for the lengths of two exact bands at distinct columns.
Quantifying over all transversals permits temporary completion of a column. -/
def BandFee (p N R T : ℕ) : Prop :=
  ∀ {u A B e J b g : ℕ} {H : Finset ℕ}, u+A+e+B ≤ R → hits p N H → H.card ≤ R+J →
    1 ≤ b → b ≤ p → 1 ≤ g → g ≤ p → b ≠ g →
    (∀ i,i < A → (u+i)*p+b∈H) → (∀ i,i < B → (u+A+e+i)*p+g∈H) →
    min A B ≤ 4*(e+J+3)+2*(e+J+1)*T

theorem divisor_band_fee {p N R : ℕ} (prime : p.Prime) (Rp : R < p) (fits : R*p ≤ N) :
    BandFee p N R (divisorBound (2*p^2)) :=
  fun {_ _ _ _ _ _ _ _} => shorter_run_bound prime Rp fits

theorem near_band_bound {p N R J u m v b g T : ℕ} {H : Finset ℕ}
    (bound : BandFee p N R T) (um : u ≤ m) (mv : m < v) (vR : v ≤ R)
    (hit : hits p N H) (budget : H.card ≤ R+J) (bl : 1 ≤ b) (bp : b ≤ p)
    (gl : 1 ≤ g) (gp : g ≤ p) (distinct : b ≠ g) (left : ∀ i,u ≤ i → i < m → i*p+b∈H) :
    let B := (missing p H g (m+1) v).card
    min (m-u) (v-(m+1)) ≤ 4*(B+J+4)+2*(B+J+2)*T := by
  classical
  let bad := missing p H g (m+1) v
  let A := bad.image (fun i => i*p+g)
  let H' := H ∪ A
  have inside : H ⊆ H' := subset_union_left
  have newhit : hits p N H' := by
    intro f good;obtain ⟨i,il,mem⟩ := hit f good;exact ⟨i,il,inside mem⟩
  have newbudget : H'.card ≤ R+(J+bad.card) := by
    have n := card_union_le H A;have n' : A.card ≤ bad.card := card_image_le
    dsimp only [H'];omega
  have rhs (i : ℕ) (mi : m+1 ≤ i) (iv : i < v) : i*p+g∈H' := by
    by_cases h : i*p+g∈H
    · exact inside h
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨mi,iv⟩,h⟩))
  have res := bound (u:=u) (A:=m-u) (B:=v-(m+1)) (e:=1) (by omega)
    newhit newbudget bl bp gl gp distinct
    (fun i hi => inside (left _ (by omega) (by omega))) (fun i hi => rhs _ (by omega) (by omega))
  dsimp only;change min _ _ ≤ 4*(bad.card+J+4)+2*(bad.card+J+2)*_ 
  convert res using 1;ring

theorem concentration_of_fee {p N R J t T : ℕ} {H : Finset ℕ} (prime : p.Prime) (Rp : R=p-1)
    (fits : R*p ≤ N) (hit : hits p N H) (budget : H.card ≤ R+J) (root : p ≤ t*t) (bound : BandFee p N R T) :
    let Q := 8*(t+(J+1)+1)
    let W := Q+J+4
    ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c 0 R).card+W ≤ (8*(T+1))^J*(2*W) := by
  classical
  let K := 8*(T+1)
  let Q := 8*(t+(J+1)+1)
  let W := Q+J+4
  have pp := prime.two_le
  have kw : 2 ≤ K := by dsimp [K];omega
  have wpos : 1 ≤ W := by dsimp [W];omega
  have space : p*(p-1) ≤ N := by simpa [Rp,Nat.mul_comm] using fits
  have localBudget : H.card ≤ p+(J+1)-2 := by omega
  have longBand {u v : ℕ} (uv : u ≤ v) (vR : v ≤ R) (long : Q ≤ v-u)
      (one : ∀ i,u ≤ i → i < v → (rowHoles p i H).card=1) :
      ∃ c,1 ≤ c ∧ c ≤ p ∧ ∀ i,u ≤ i → i < v → i*p+c∈H := by
    have loc := (Nat.mul_le_mul_right p (show u+(v-u) ≤ R by omega)).trans fits
    obtain ⟨b,bl,bp,full⟩ := actual_long_column (u:=u) (L:=v-u) (by omega) loc space hit localBudget root long
      (fun i hi => one _ (by omega) (by omega))
    exact ⟨b,bl,bp,fun i ui iv => by simpa only [Nat.add_sub_of_le ui] using full (i-u) (by omega)⟩
  have regular {u v : ℕ} (uv : u ≤ v) (vR : v ≤ R) (none : ¬(exceptions p H u v).Nonempty) :
      ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c u v).card ≤ Q := by
    by_cases short : v-u < Q
    · exact ⟨1,le_rfl,by omega,(missing_length ..).trans short.le⟩
    · obtain ⟨c,c1,cp,all⟩ := longBand uv vR (by omega) (fun i ui iv => by
        by_contra bad;exact none ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨ui,iv⟩,bad⟩⟩)
      exact ⟨c,c1,cp,by rw [no_missing all,card_empty];omega⟩
  have each (n : ℕ) : ∀ u v,u ≤ v → v ≤ R → (exceptions p H u v).card ≤ n →
      ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c u v).card+W ≤ K^n*(2*W) := by
    induction n with
    | zero =>
        intro u v uv vR size
        obtain ⟨c,c1,cp,small⟩ := regular uv vR (fun h => by have := card_pos.mpr h;omega)
        refine ⟨c,c1,cp,?_⟩;rw [pow_zero,one_mul];dsimp only [W];omega
    | succ n ih =>
        intro u v uv vR size
        by_cases exists_ : (exceptions p H u v).Nonempty
        · obtain ⟨m,um,mv,ones,dec⟩ := split_first_exception exists_
          obtain ⟨g,gl,gp,old⟩ := ih (m+1) v (by omega) vR (by omega)
          let B := (missing p H g (m+1) v).card
          change B+W ≤ K^n*(2*W) at old
          have final_ {c : ℕ} (c1 : 1 ≤ c) (cp : c ≤ p) (paid : (missing p H c u v).card+W ≤ K*(B+W)) :
              ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c u v).card+W ≤ K^(n+1)*(2*W) := by
            refine ⟨c,c1,cp,paid.trans ?_⟩
            calc K*(B+W) ≤ K*(K^n*(2*W)) := Nat.mul_le_mul_left _ old
                 _ = _ := by rw [pow_succ];ring
          have cheap {c : ℕ} (small : (missing p H c u v).card ≤ B+Q+1) :
              (missing p H c u v).card+W ≤ K*(B+W) := by
            have dbl := Nat.mul_le_mul_right (B+W) kw
            have room : Q+1 ≤ W := by dsimp only [W];omega
            omega
          have cutG := missing_split (p:=p) (c:=g) (u:=u) (m:=m) (v:=v) (H:=H)
          change _ ≤ _+1+B at cutG
          by_cases short : m-u < Q
          · exact final_ gl gp (cheap (by have := missing_length p g u m H;omega))
          · obtain ⟨b,bl,bp,all⟩ := longBand um (by omega) (by omega) ones
            have cutB := missing_split (p:=p) (c:=b) (u:=u) (m:=m) (v:=v) (H:=H)
            rw [no_missing all,card_empty] at cutB
            by_cases same : b=g
            · subst b;exact final_ gl gp (cheap (by dsimp only [B];omega))
            · have meet := near_band_bound bound um mv vR hit budget bl bp gl gp same all
              change min (m-u) (v-(m+1)) ≤ 4*(B+J+4)+2*(B+J+2)*T at meet
              have grow {C : ℕ} (fee : C ≤ B+1+min (m-u) (v-(m+1))) : C+W ≤ K*(B+W) := by
                have wj : J+4 ≤ W := by dsimp only [W];omega
                have paid := Nat.mul_le_mul_right T (show B+J+2 ≤ B+W by omega)
                dsimp only [K];nlinarith only [fee,meet,wj,wpos,paid,Nat.zero_le (T*(B+W))]
              by_cases leftShorter : m-u ≤ v-(m+1)
              · exact final_ gl gp (grow (by rw [min_eq_left leftShorter];have := missing_length p g u m H;omega))
              · exact final_ bl bp (grow (by rw [min_eq_right (by omega)];have := missing_length p b (m+1) v H;omega))
        · obtain ⟨c,c1,cp,small⟩ := regular uv vR exists_
          have power : 1 ≤ K^(n+1) := Nat.one_le_pow _ _ (by omega)
          have large := Nat.mul_le_mul_right (2*W) power
          refine ⟨c,c1,cp,?_⟩;dsimp only [W] at *;omega
  exact each J 0 R (Nat.zero_le _) le_rfl (exceptional_budget prime.pos fits hit budget)

theorem concentration {p N R J t : ℕ} {H : Finset ℕ} (prime : p.Prime) (Rp : R=p-1)
    (fits : R*p ≤ N) (hit : hits p N H) (budget : H.card ≤ R+J) (root : p ≤ t*t) :
    let T := divisorBound (2*p^2)
    let Q := 8*(t+(J+1)+1)
    let W := Q+J+4
    ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c 0 R).card+W ≤ (8*(T+1))^J*(2*W) := by
  have hp := prime.two_le
  exact concentration_of_fee prime Rp fits hit budget root (divisor_band_fee prime (by omega) fits)

#print axioms concentration
end Erdos142PrimeRigidity
