import EmparelhamentoDeAusencias
import LinhasDeUmaUnicaAusencia
import AusenciasPorLinha

/-! Find a long singleton block by disjoint blocks. In the complete
column containing a band, move to its first retained site on either side. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2200000

theorem clean_block {R j A : ℕ} {E : Finset ℕ} (budget : E.card < j) (fits : j*A ≤ R) :
    ∃ u,u+A ≤ R ∧ ∀ i,i < A → u+i∉E := by
  classical
  by_contra! no
  have pick (k : Fin j) : ∃ i,i<A ∧ k.val*A+i∈E := by
    have lim := (Nat.mul_le_mul_right A (show k.val+1 ≤ j from k.isLt)).trans fits
    rw [Nat.succ_mul] at lim
    simpa using no (k.val*A) lim
  choose i small mem using pick
  let f (k : Fin j) : E := ⟨k.val*A+i k,mem k⟩
  have growing : StrictMono f := by
    intro k l kl
    have lim := Nat.mul_le_mul_right A (show k.val+1 ≤ l.val from kl)
    rw [Nat.succ_mul] at lim
    change k.val*A+i k < l.val*A+i l
    have s := small k;omega
  have size := Fintype.card_le_of_injective f growing.injective
  simp only [Fintype.card_fin,Fintype.card_coe] at size;omega

theorem singleton_block {p N j A : ℕ} {H : Finset ℕ} (pp : 1 ≤ p) (hj : 1 ≤ j)
    (space : (p-1)*p ≤ N) (hit : hits p N H) (budget : H.card ≤ p+j-2) (fits : j*A ≤ p-1) :
    ∃ u,u+A ≤ p-1 ∧ ∀ i,i<A → (rowHoles p (u+i) H).card=1 := by
  have cap := exceptional_budget pp space hit (J:=j-1) (by omega : H.card ≤ (p-1)+(j-1))
  obtain ⟨u,high,plain⟩ := clean_block (show (exceptions p H 0 (p-1)).card < j by omega) fits
  refine ⟨u,high,fun i ii => ?_⟩
  by_contra ne;exact plain i ii (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,ne⟩)

theorem index_in_column {p c x : ℕ} (pp : 0 < p) (c1 : 1 ≤ c) (cp : c ≤ p)
    (x1 : 1 ≤ x) (same : x%p=c%p) : x=row p x*p+c := by
  let y := row p x*p+c
  have bounds := (row_iff (i:=row p x) pp x1).mp rfl
  rw [Nat.succ_mul] at bounds
  have mod_ : x ≡ y [MOD p] := by change x%p=(row p x*p+c)%p;simpa [Nat.add_mod] using same
  rcases lt_trichotomy x y with lt|eq|gt
  · have b := Nat.le_of_dvd (show 0 < y-x by omega) mod_.dvd';dsimp only [y] at *;omega
  · exact eq
  · have b := Nat.le_of_dvd (show 0 < x-y by omega) mod_.symm.dvd';dsimp only [y] at *;omega

theorem first_retained {p N c u A : ℕ} {H : Finset ℕ} (pp : 0 < p) (c1 : 1 ≤ c) (cp : c ≤ p)
    (pos : 0 < A) (fit : (u+A)*p ≤ N) (band : ∀ i,i<A → (u+i)*p+c∈H)
    (kept : ∃ x,x∈Icc 1 N ∧ x%p=c%p ∧ x∉H) :
    ∃ x,x∈Icc 1 N ∧ x∉H ∧
      ((x+A*p ≤ N ∧ ∀ k∈Icc 1 A,x+k*p∈H) ∨
       (A*p < x ∧ ∀ k∈Icc 1 A,x-k*p∈H)) := by
  classical
  obtain ⟨z,inside,same,missing⟩ := kept
  obtain ⟨z1,zN⟩ := mem_Icc.mp inside
  let s := row p z
  have zs : z=s*p+c := index_in_column pp c1 cp z1 same
  let Q (i : ℕ) := i*p+c∈H
  have absent : ¬Q s := by simpa only [Q,←zs] using missing
  have full {i : ℕ} (lo : u ≤ i) (hi : i < u+A) : Q i := by
    have h := band (i-u) (by omega)
    simpa only [show u+(i-u)=i by omega,Q] using h
  by_cases left_ : s < u
  · let E := (range u).filter (fun i => ¬Q i)
    have first : E.Nonempty := ⟨s,mem_filter.mpr ⟨mem_range.mpr left_,absent⟩⟩
    let q := E.max' first
    have qm : q∈E := E.max'_mem first
    obtain ⟨qu,qa⟩ := mem_filter.mp qm
    have qu' := mem_range.mp qu
    have low := Nat.mul_le_mul_right p (show q+A+1 ≤ u+A by omega)
    rw [Nat.succ_mul,Nat.add_mul] at low
    refine ⟨q*p+c,mem_Icc.mpr ⟨by omega,by omega⟩,qa,Or.inl ⟨by omega,?_⟩⟩
    intro k hk;obtain ⟨k1,ka⟩ := mem_Icc.mp hk
    have local_ : Q (q+k) := by
      by_cases close : q+k<u
      · by_contra ne
        have high := E.le_max' (q+k) (mem_filter.mpr ⟨mem_range.mpr close,ne⟩)
        change q+k ≤ q at high;omega
      · exact full (by omega) (by omega)
    simpa only [Q,Nat.add_mul,show q*p+k*p+c=q*p+c+k*p by omega] using local_
  · let E := (Icc u s).filter (fun i => ¬Q i)
    have first : E.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,absent⟩⟩
    let q := E.min' first
    have qm : q∈E := E.min'_mem first
    obtain ⟨qs,qa⟩ := mem_filter.mp qm
    obtain ⟨qu,small⟩ := mem_Icc.mp qs
    have high : u+A ≤ q := by by_contra! h;exact qa (full qu h)
    have end_ := Nat.mul_le_mul_right p small
    have beg := Nat.mul_le_mul_right p (show A ≤ q by omega)
    refine ⟨q*p+c,mem_Icc.mpr ⟨by omega,by omega⟩,qa,Or.inr ⟨by omega,?_⟩⟩
    intro k hk;obtain ⟨k1,ka⟩ := mem_Icc.mp hk
    have local_ : Q (q-k) := by
      by_contra ne
      have bound := E.min'_le (q-k) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ne⟩)
      change q ≤ q-k at bound;omega
    have decomp := congrArg (·*p) (show q-k+k=q by omega)
    simp only [Nat.add_mul] at decomp
    change (q-k)*p+c∈H at local_
    rwa [show q*p+c-k*p=(q-k)*p+c by omega]

#print axioms singleton_block
#print axioms first_retained
end Erdos142PrimeRigidity
