import EnvelopeDosSaltos

/-! For four-term progressions the finite optima at 5 and 13 are incompatible. -/
namespace Erdos142FourTermPrefixObstruction
open Finset Erdos142Seven Erdos142TernaryAssembly
open ProgressionProduct (card_le_maxCard extremizer)
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000

private def four (S : Finset ℕ) : Prop := ∃ a∈S,∃ b∈S,a<b ∧ 2*b-a∈S ∧ 3*b-2*a∈S
private instance (S : Finset ℕ) : Decidable (four S) := by unfold four; infer_instance
private def W : Finset ℕ := {1,2,3,5}
private def V : Finset ℕ := {1,2,3,6,7,8,10,11,13}

private theorem good {S : Finset ℕ} (t : ¬four S) : (S:Set ℕ).IsAPOfLengthFree 4 := by
  apply (Erdos142Seven.free_iff (by decide) _).mpr
  intro a d hd run
  have h0 := run 0 (by decide)
  have h1 := run 1 (by decide)
  have h2 := run 2 (by decide)
  have h3 := run 3 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Finset.mem_coe] at h0 h1 h2 h3
  exact t ⟨a,h0,a+d,h1,by omega,by simpa only [show 2*(a+d)-a=a+2*d by omega] using h2,by simpa only [show 3*(a+d)-2*a=a+3*d by omega] using h3⟩

private theorem no_four {A : Set ℕ} (safe : A.IsAPOfLengthFree 4) {S : Finset ℕ} (site : (S:Set ℕ)⊆A) :
    ¬four S := by
  rintro ⟨a,ha,b,hb,lt,hc,he⟩
  have restricted : (S:Set ℕ).IsAPOfLengthFree 4 := fun t sub ht => safe t (sub.trans site) ht
  apply (Erdos142Seven.free_iff (by decide) _).mp restricted a (b-a) (by omega)
  intro i hi
  interval_cases i <;> simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Finset.mem_coe]
  · exact ha
  · simpa only [Nat.add_sub_of_le lt.le] using hb
  · simpa only [show a+2*(b-a)=2*b-a by omega] using hc
  · simpa only [show a+3*(b-a)=3*b-2*a by omega] using he

private theorem nine_sets : ∀ S∈(Icc 1 13 : Finset ℕ).powersetCard 9,
    4 ≤ (S.filter (·≤5)).card → four S := by decide +kernel

private theorem incompatible : ∀ S∈(Icc 1 13 : Finset ℕ).powerset,
    ¬four S → (S.filter (·≤5)).card ≤ 3 ∨ S.card ≤ 8 := by
  intro S hs goodS
  by_contra! h
  obtain ⟨P,ps,cp⟩ := exists_subset_card_eq (s:=S.filter (·≤5)) (show 4 ≤ _ by omega)
  obtain ⟨T,pt,ts,ct⟩ := exists_subsuperset_card_eq (ps.trans (filter_subset _ _)) (show P.card ≤ 9 by omega) (show 9 ≤ S.card by omega)
  have incl : P ⊆ T.filter (·≤5) := fun x hx => mem_filter.mpr ⟨pt hx,(mem_filter.mp (ps hx)).2⟩
  have sub := mem_powerset.mp hs
  have q := nine_sets T (mem_powersetCard.mpr ⟨ts.trans sub,ct⟩) ((cp.symm).trans_le (card_le_card incl))
  obtain ⟨a,ha,b,hb,ab,h2,h3⟩ := q
  exact goodS ⟨a,ts ha,b,ts hb,ab,ts h2,ts h3⟩

theorem two_prefixes {A : Set ℕ} (free : A.IsAPOfLengthFree 4) :
    count A 5 ≤ 3 ∨ count A 13 ≤ 8 := by
  classical
  let S := prefixSet A 13
  have sub : S ⊆ Icc 1 13 := fun x hx => mem_Icc.mpr (in_prefix.mp hx).1
  have clean := no_four free (S:=S) (fun x h => (in_prefix.mp h).2)
  have eq : S.filter (·≤5)=prefixSet A 5 := by
    ext x
    simp only [S,mem_filter,in_prefix]
    constructor
    · rintro ⟨⟨⟨lo,_⟩,mem⟩,hi⟩
      exact ⟨⟨lo,hi⟩,mem⟩
    · rintro ⟨⟨lo,hi⟩,mem⟩
      exact ⟨⟨⟨lo,by omega⟩,mem⟩,hi⟩
  simpa only [eq,count,S] using incompatible S (mem_powerset.mpr sub) clean

theorem factor_lower {A : Set ℕ} (free : A.IsAPOfLengthFree 4) {c : ℝ}
    (bound : ∀ n,(r 4 n:ℝ) ≤ c*(count A n:ℝ)) : (9:ℝ)/8 ≤ c := by
  have w : 4 ≤ r 4 5 := by
    have h := card_le_maxCard (S:=W) (by decide : W⊆Icc 1 5) (good (S:=W) (by decide))
    exact (show W.card=4 by decide) ▸ h
  have v : 9 ≤ r 4 13 := by
    have h := card_le_maxCard (S:=V) (by decide : V⊆Icc 1 13) (good (S:=V) (by decide))
    exact (show V.card=9 by decide) ▸ h
  have wk : (4:ℝ) ≤ c*(count A 5:ℝ) := (by exact_mod_cast w : (4:ℝ) ≤ r 4 5).trans (bound 5)
  have vk : (9:ℝ) ≤ c*(count A 13:ℝ) := (by exact_mod_cast v : (9:ℝ) ≤ r 4 13).trans (bound 13)
  have pos : 0 ≤ c := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg (count A 13) : (0:ℝ) ≤ _)
    linarith
  rcases two_prefixes free with a|a
  · have h : (count A 5:ℝ) ≤ 3 := by exact_mod_cast a
    nlinarith only [wk,mul_le_mul_of_nonneg_left h pos]
  · have h : (count A 13:ℝ) ≤ 8 := by exact_mod_cast a
    nlinarith only [vk,mul_le_mul_of_nonneg_left h pos]

private def T : Finset ℕ := {1,2,3,5,6,8,9,10}

private theorem cap_by_check {N m : ℕ} (test : ∀ S∈(Icc 1 N : Finset ℕ).powersetCard (m+1),four S) : r 4 N ≤ m := by
  obtain ⟨S,room,free,size⟩ := extremizer (k:=4) (by decide) N
  by_contra! big
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (s:=S) (show m+1 ≤ S.card by rw [size]; exact big)
  exact no_four free (S:=T) (fun _ h => sub h) (test _ (mem_powersetCard.mpr ⟨sub.trans room,card⟩))

private theorem bound0 : r 4 0 ≤ 0 := cap_by_check (by decide +kernel)
private theorem bound1 : r 4 1 ≤ 1 := cap_by_check (by decide +kernel)
private theorem bound2 : r 4 2 ≤ 2 := cap_by_check (by decide +kernel)
private theorem bound3 : r 4 3 ≤ 3 := cap_by_check (by decide +kernel)
private theorem bound4 : r 4 4 ≤ 3 := cap_by_check (by decide +kernel)
private theorem bound5 : r 4 5 ≤ 4 := cap_by_check (by decide +kernel)
private theorem bound6 : r 4 6 ≤ 5 := cap_by_check (by decide +kernel)
private theorem bound7 : r 4 7 ≤ 5 := cap_by_check (by decide +kernel)
private theorem bound8 : r 4 8 ≤ 6 := cap_by_check (by decide +kernel)
private theorem bound9 : r 4 9 ≤ 7 := cap_by_check (by decide +kernel)
private theorem bound10 : r 4 10 ≤ 8 := cap_by_check (by decide +kernel)
private theorem bound11 : r 4 11 ≤ 8 := cap_by_check (by decide +kernel)
private theorem bound12 : r 4 12 ≤ 8 := cap_by_check (by decide +kernel)
private theorem bound13 : r 4 13 ≤ 9 := cap_by_check (by decide +kernel)

theorem thirteen_attained : ∃ A : Set ℕ,A.IsAPOfLengthFree 4 ∧ ∀ n ≤ 13,8*r 4 n ≤ 9*count A n := by
  refine ⟨T,good (S:=T) (by decide),?_⟩
  intro n hn
  have val : count (T:Set ℕ) n=(T.filter (·≤n)).card := by
    unfold count
    congr 1
    ext x
    simp only [mem_filter,in_prefix,Finset.mem_coe]
    have positive (h : x∈T) : 1≤x := by
      have s : T⊆Icc 1 13 := by decide
      exact (mem_Icc.mp (s h)).1
    constructor
    · rintro ⟨⟨_,up⟩,mem⟩; exact ⟨mem,up⟩
    · rintro ⟨mem,up⟩; exact ⟨⟨positive mem,up⟩,mem⟩
  rw [val]
  interval_cases n
  · exact (Nat.mul_le_mul_left 8 bound0).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound1).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound2).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound3).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound4).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound5).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound6).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound7).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound8).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound9).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound10).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound11).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound12).trans (by decide +kernel)
  · exact (Nat.mul_le_mul_left 8 bound13).trans (by decide +kernel)
#print axioms factor_lower
#print axioms thirteen_attained
end Erdos142FourTermPrefixObstruction
