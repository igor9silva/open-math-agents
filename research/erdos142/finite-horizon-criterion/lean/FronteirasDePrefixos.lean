import EnvelopeDosSaltos

namespace Erdos142PrefixFrontier
open Finset Erdos142Seven Erdos142TernaryAssembly
set_option maxHeartbeats 2000000

def containsRun (k n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a∈S, ∃ d∈Icc 1 n, ∀ i∈range k, a+i*d∈S
instance (k n : ℕ) (S : Finset ℕ) : Decidable (containsRun k n S) := by
  unfold containsRun; infer_instance

theorem certified_lower {k n v : ℕ} (hk : 1<k) (S : Finset ℕ) (fit : S⊆Icc 1 n)
    (safe : ¬containsRun k n S) (size : S.card=v) : v ≤ r k n := by
  have good : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff hk _).mpr
    intro a d hd run
    have first := run 0 (by omega)
    have second := fit (run 1 (by omega))
    simp only [zero_mul,add_zero,mem_coe] at first
    have stop := (mem_Icc.mp second).2
    simp only [one_mul] at stop
    exact safe ⟨a,first,d,mem_Icc.mpr ⟨hd,by omega⟩,fun i hi => run i (mem_range.mp hi)⟩
  exact size ▸ ProgressionProduct.card_le_maxCard fit good

def finishingRun (k n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ d∈Icc 1 n, ∀ i∈range k, n-(k-1)*d+i*d∈S
instance (k n : ℕ) (S : Finset ℕ) : Decidable (finishingRun k n S) := by
  unfold finishingRun; infer_instance

def frontier (k : ℕ) (quota : ℕ→ℕ) : ℕ→Finset (Finset ℕ)
  | 0 => {∅}
  | n+1 => (((frontier k quota n).biUnion fun S => {S,insert (n+1) S}).filter
      fun S => quota (n+1) ≤ S.card ∧ ¬finishingRun k (n+1) S)

theorem reachable {k : ℕ} (hk : 1<k) {A : Set ℕ} (free : A.IsAPOfLengthFree k)
    (quota : ℕ→ℕ) (N : ℕ) (bound : ∀ n≤N,quota n ≤ count A n) :
    prefixSet A N ∈ frontier k quota N := by
  classical
  induction N with
  | zero =>
    have h : prefixSet A 0=∅ := by ext x; simp [in_prefix]; omega
    simp [h,frontier]
  | succ n ih =>
    have old := ih (fun i hi => bound i (by omega))
    have extn : prefixSet A (n+1)=prefixSet A n ∨ prefixSet A (n+1)=insert (n+1) (prefixSet A n) := by
      by_cases mem : n+1∈A
      · right; ext x; simp only [in_prefix,mem_insert]
        constructor
        · rintro ⟨⟨left,right⟩,ax⟩; by_cases e : x=n+1
          · exact Or.inl e
          · exact Or.inr ⟨⟨left,by omega⟩,ax⟩
        · rintro (rfl|⟨⟨left,right⟩,ax⟩)
          · exact ⟨⟨by omega,le_rfl⟩,mem⟩
          · exact ⟨⟨left,by omega⟩,ax⟩
      · left; ext x; simp only [in_prefix]
        constructor
        · rintro ⟨⟨left,right⟩,ax⟩
          have ne : x≠n+1 := fun e => mem (e ▸ ax)
          exact ⟨⟨left,by omega⟩,ax⟩
        · rintro ⟨⟨left,right⟩,ax⟩; exact ⟨⟨left,by omega⟩,ax⟩
    apply mem_filter.mpr
    refine ⟨mem_biUnion.mpr ⟨prefixSet A n,old,?_⟩,bound _ le_rfl,?_⟩
    · simpa only [mem_insert,mem_singleton] using extn
    · rintro ⟨d,hd,run⟩
      exact (free_iff hk _).mp free _ d (mem_Icc.mp hd).1 (fun i hi => (in_prefix.mp (run i (mem_range.mpr hi))).2)

theorem quota_necessary {a b t : ℕ} {x y : ℕ} {c : ℝ} (hb : 0<b) (hy : 0<y)
    (site : y ≤ x) (estimate : (x:ℝ) ≤ c*t) (small : c < a/b)
    (q : ℕ) (threshold : a*(q-1) ≤ b*y) : q ≤ t := by
  by_contra! fail
  have pos : 0<t := by
    by_contra! h
    have z : t=0 := by omega
    have xn : (x:ℝ) ≤ 0 := by simpa only [z,Nat.cast_zero,mul_zero] using estimate
    have xp : (0:ℝ)<x := by exact_mod_cast (hy.trans_le site)
    exact (not_lt_of_ge xn) xp
  have sc : c*(b:ℝ)<a := (lt_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mp small
  have comp := mul_lt_mul_of_pos_right sc (by exact_mod_cast pos : (0:ℝ)<t)
  have xb := mul_le_mul_of_nonneg_right estimate (Nat.cast_nonneg b)
  have ll : b*y ≤ b*x := Nat.mul_le_mul_left _ site
  have rr : a*t ≤ a*(q-1) := Nat.mul_le_mul_left _ (by omega)
  have z : a*t ≤ b*x := rr.trans (threshold.trans ll)
  have zz : (a:ℝ)*t ≤ (b:ℝ)*x := by exact_mod_cast z
  linarith only [comp,xb,zz]

end Erdos142PrefixFrontier
