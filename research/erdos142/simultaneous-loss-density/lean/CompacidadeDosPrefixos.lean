import EnvelopeDosSaltos

/-! A simultaneous prefix problem has a solution exactly when all of its finite horizons do. -/
namespace Erdos142PrefixCompactness
open Finset Erdos142Seven Erdos142TernaryAssembly Filter
open scoped Topology
set_option maxHeartbeats 1200000

theorem local_to_global {k : ℕ} (hk : 1<k) (P : ℕ→ℕ→Prop)
    (localSol : ∀ H : ℕ,∃ S : Set ℕ,S.IsAPOfLengthFree k ∧ ∀ n≤H,P n (count S n)) :
    ∃ A : Set ℕ,A.IsAPOfLengthFree k ∧ ∀ n,P n (count A n) := by
  classical
  choose sets good profile using localSol
  let f : ℕ→ℕ→Bool := fun H x => decide (x∈sets H)
  obtain ⟨u,φ,strict,converges⟩ := CompactSpace.tendsto_subseq f
  let A : Set ℕ := {x | u x=true}
  have stable (x : ℕ) : ∀ᶠ j in atTop, (x∈sets (φ j) ↔ x∈A) := by
    have atx := (tendsto_pi_nhds.mp converges) x
    have ones : {u x} ∈ 𝓝 (u x) := (isOpen_discrete ({u x} : Set Bool)).mem_nhds (Set.mem_singleton _)
    filter_upwards [atx ones] with j hj
    have eq : decide (x∈sets (φ j))=u x := hj
    change x∈sets (φ j) ↔ u x=true
    rw [←eq]; simp
  have agree (T : Finset ℕ) : ∀ᶠ j in atTop,∀ x∈T,(x∈sets (φ j) ↔ x∈A) :=
    (eventually_all_finset T).mpr (fun x _ => stable x)
  refine ⟨A,?_,?_⟩
  · apply (free_iff hk _).mpr
    intro a d hd run
    let T := (range k).image (fun i => a+i*d)
    obtain ⟨j,hj⟩ := (agree T).exists
    exact (free_iff hk _).mp (good (φ j)) a d hd (fun i hi =>
      (hj _ (mem_image_of_mem _ (mem_range.mpr hi))).mpr (run i hi))
  · intro n
    obtain ⟨j,hj,hbig⟩ := ((agree (Icc 1 n)).and (strict.tendsto_atTop.eventually_ge_atTop n)).exists
    have eq : prefixSet (sets (φ j)) n=prefixSet A n := by
      ext x
      simp only [in_prefix]
      constructor
      · rintro ⟨loc,mem⟩; exact ⟨loc,(hj _ (mem_Icc.mpr loc)).mp mem⟩
      · rintro ⟨loc,mem⟩; exact ⟨loc,(hj _ (mem_Icc.mpr loc)).mpr mem⟩
    simpa only [count,eq] using profile (φ j) n hbig

theorem finite_horizons_iff {k : ℕ} (hk : 1<k) (P : ℕ→ℕ→Prop) :
    (∃ A : Set ℕ,A.IsAPOfLengthFree k ∧ ∀ n,P n (count A n)) ↔
    ∀ H,∃ S : Finset ℕ,S⊆Icc 1 H ∧ (S:Set ℕ).IsAPOfLengthFree k ∧
      ∀ n≤H,P n (count (S:Set ℕ) n) := by
  constructor
  · rintro ⟨A,free,all⟩ H
    let S := prefixSet A H
    have site : (S:Set ℕ)⊆A := fun x hx => (in_prefix.mp hx).2
    refine ⟨S,fun x hx => mem_Icc.mpr (in_prefix.mp hx).1,
      fun t ht hp => free t (ht.trans site) hp,?_⟩
    intro n hn
    have eq : prefixSet (S:Set ℕ) n=prefixSet A n := by
      ext x
      simp only [in_prefix,mem_coe,S]
      constructor
      · rintro ⟨loc,_,mem⟩; exact ⟨loc,mem⟩
      · rintro ⟨loc,mem⟩; exact ⟨loc,⟨loc.1,loc.2.trans hn⟩,mem⟩
    simpa only [count,eq] using all n
  · intro localSol
    apply local_to_global hk P
    intro H
    obtain ⟨S,_,safe,prof⟩ := localSol H
    exact ⟨S,safe,prof⟩

#print axioms finite_horizons_iff

/-- Exact finite feasibility at every horizon gives one genuinely infinite witness at the same factor. -/
theorem uniform_factor_iff {k : ℕ} (hk : 3≤k) (c : ℝ) :
    (∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧ ∀ n,(r k n:ℝ) ≤ c*count A n) ↔
    ∀ H,∃ S : Finset ℕ,S⊆Icc 1 H ∧ (S:Set ℕ).IsAPOfLengthFree k ∧
      ∀ n≤H,(r k n:ℝ) ≤ c*count (S:Set ℕ) n := by
  let P := fun (n m : ℕ) => (r k n:ℝ) ≤ c*m
  have bridge := finite_horizons_iff (k:=k) (by omega) P
  constructor
  · rintro ⟨A,_,safe,bound⟩; exact bridge.mp ⟨A,safe,bound⟩
  · intro localSol
    obtain ⟨A,safe,bound⟩ := bridge.mpr localSol
    refine ⟨A,?_,safe,bound⟩
    intro finite
    have cap (n : ℕ) : count A n ≤ finite.toFinset.card :=
      card_le_card (fun _ hx => finite.mem_toFinset.mpr (in_prefix.mp hx).2)
    obtain ⟨m,hm⟩ := exists_nat_gt (max c 0 * (finite.toFinset.card:ℝ))
    have mr : m ≤ r k (3^m) := Nat.lt_two_pow_self.le.trans (ProgressionProduct.cantor_lower hk m)
    have rr : (m:ℝ) ≤ r k (3^m) := by exact_mod_cast mr
    have cc : c*(count A (3^m):ℝ) ≤ max c 0 * finite.toFinset.card :=
      mul_le_mul (le_max_left _ _) (by exact_mod_cast cap (3^m)) (Nat.cast_nonneg _) (le_max_right _ _)
    exact (not_le_of_gt hm) (rr.trans ((bound (3^m)).trans cc))

#print axioms uniform_factor_iff
end Erdos142PrefixCompactness
