import EnvelopeDosSaltos

/-! A quarter loss in multiplicative factor is already forced by two
incompatible finite optima at lengths five and nine for triples. -/
namespace Erdos142PrefixObstruction
open Finset Erdos142Seven Erdos142TernaryAssembly
open ProgressionProduct (card_le_maxCard extremizer)
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000

private def triple (S : Finset ℕ) : Prop := ∃ a∈S,∃ b∈S,a<b ∧ 2*b-a∈S
private instance (S : Finset ℕ) : Decidable (triple S) := by unfold triple; infer_instance
private def W : Finset ℕ := {1,2,4,5}
private def V : Finset ℕ := {1,2,4,8,9}

private theorem good {S : Finset ℕ} (t : ¬triple S) : (S:Set ℕ).IsAPOfLengthFree 3 := by
  apply (Erdos142Seven.free_iff (by decide) _).mpr
  intro a d hd run
  have h0 := run 0 (by decide)
  have h1 := run 1 (by decide)
  have h2 := run 2 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Finset.mem_coe] at h0 h1 h2
  exact t ⟨a,h0,a+d,h1,by omega,by simpa only [show 2*(a+d)-a=a+2*d by omega] using h2⟩

private theorem no_triple {A : Set ℕ} (safe : A.IsAPOfLengthFree 3) {S : Finset ℕ} (site : (S:Set ℕ)⊆A) :
    ¬triple S := by
  rintro ⟨a,ha,b,hb,lt,hc⟩
  have restricted : (S:Set ℕ).IsAPOfLengthFree 3 := fun t sub ht => safe t (sub.trans site) ht
  apply (Erdos142Seven.free_iff (by decide) _).mp restricted a (b-a) (by omega)
  intro i hi
  interval_cases i <;> simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Finset.mem_coe]
  · exact ha
  · simpa only [Nat.add_sub_of_le lt.le] using hb
  · simpa only [show a+2*(b-a)=2*b-a by omega] using hc

private theorem incompatible : ∀ S∈(Icc 1 9 : Finset ℕ).powerset,
    ¬triple S → (S.filter (·≤5)).card ≤ 3 ∨ S.card ≤ 4 := by decide +kernel

theorem two_prefixes {A : Set ℕ} (free : A.IsAPOfLengthFree 3) :
    count A 5 ≤ 3 ∨ count A 9 ≤ 4 := by
  classical
  let S := prefixSet A 9
  have sub : S ⊆ Icc 1 9 := fun x hx => mem_Icc.mpr (in_prefix.mp hx).1
  have clean := no_triple free (S:=S) (fun x h => (in_prefix.mp h).2)
  have eq : S.filter (·≤5)=prefixSet A 5 := by
    ext x
    simp only [S,mem_filter,in_prefix]
    constructor
    · rintro ⟨⟨⟨lo,_⟩,mem⟩,hi⟩
      exact ⟨⟨lo,hi⟩,mem⟩
    · rintro ⟨⟨lo,hi⟩,mem⟩
      exact ⟨⟨⟨lo,by omega⟩,mem⟩,hi⟩
  simpa only [eq,count,S] using incompatible S (mem_powerset.mpr sub) clean

theorem factor_lower {A : Set ℕ} (free : A.IsAPOfLengthFree 3) {c : ℝ}
    (bound : ∀ n,(r 3 n:ℝ) ≤ c*(count A n:ℝ)) : (5:ℝ)/4 ≤ c := by
  have w : 4 ≤ r 3 5 := by
    have h := card_le_maxCard (S:=W) (by decide : W⊆Icc 1 5) (good (S:=W) (by decide))
    exact (show W.card=4 by decide) ▸ h
  have v : 5 ≤ r 3 9 := by
    have h := card_le_maxCard (S:=V) (by decide : V⊆Icc 1 9) (good (S:=V) (by decide))
    exact (show V.card=5 by decide) ▸ h
  have wk : (4:ℝ) ≤ c*(count A 5:ℝ) := (by exact_mod_cast w : (4:ℝ) ≤ r 3 5).trans (bound 5)
  have vk : (5:ℝ) ≤ c*(count A 9:ℝ) := (by exact_mod_cast v : (5:ℝ) ≤ r 3 9).trans (bound 9)
  have pos : 0 ≤ c := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg (count A 9) : (0:ℝ) ≤ _)
    linarith
  rcases two_prefixes free with a|a
  · have h : (count A 5:ℝ) ≤ 3 := by exact_mod_cast a
    nlinarith only [wk,mul_le_mul_of_nonneg_left h pos]
  · have h : (count A 9:ℝ) ≤ 4 := by exact_mod_cast a
    nlinarith only [vk,mul_le_mul_of_nonneg_left h pos]

private theorem tight_table : ∀ S∈(Icc 1 9 : Finset ℕ).powerset, ¬triple S →
    ∀ n∈range 10, 4*(S.filter (·≤n)).card ≤ 5*(W.filter (·≤n)).card := by decide +kernel

theorem nine_attained : ∃ A : Set ℕ,A.IsAPOfLengthFree 3 ∧ ∀ n ≤ 9,4*r 3 n ≤ 5*count A n := by
  classical
  refine ⟨W,good (S:=W) (by decide),?_⟩
  intro n hn
  obtain ⟨S,room,free,size⟩ := extremizer (k:=3) (by decide) n
  have sub : S ⊆ Icc 1 9 := fun x hx => by
    have h := mem_Icc.mp (room hx); exact mem_Icc.mpr ⟨h.1,by omega⟩
  have obs := tight_table S (mem_powerset.mpr sub) (no_triple free (fun _ h => h)) n (mem_range.mpr (by omega))
  have allS : S.filter (·≤n)=S := filter_eq_self.mpr (fun x hx => (mem_Icc.mp (room hx)).2)
  have eq : W.filter (·≤n)=prefixSet (W:Set ℕ) n := by
    ext x
    simp only [mem_filter,in_prefix,Finset.mem_coe]
    have positive (h : x∈W) : 1≤x := by
      have s : W⊆Icc 1 5 := by decide
      exact (mem_Icc.mp (s h)).1
    constructor
    · rintro ⟨hw,hn⟩; exact ⟨⟨positive hw,hn⟩,hw⟩
    · rintro ⟨⟨_,hn⟩,hw⟩; exact ⟨hw,hn⟩
  simpa only [allS,eq,size,count] using obs

#print axioms factor_lower
#print axioms nine_attained
end Erdos142PrefixObstruction
