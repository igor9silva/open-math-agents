import MetadeDensaModulo101

/-! A normalization for the nine-quartic branch at size 31. If no affine
copy of the nonzero fourth powers contains ten points, then some centre
outside the set has quartic occupancies 9, 9, 9 and 4. The centre can
also avoid any four prescribed positions. -/
namespace Erdos142QuarterPeaks
open Finset Erdos142AffineMoments Erdos142DenseHalves
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000

abbrev Q₀ : Finset K := quarter
abbrev Q₁ : Finset K := dilate 2 quarter
abbrev Q₂ : Finset K := dilate 4 quarter
abbrev Q₃ : Finset K := dilate 8 quarter

private theorem geometry :
    Q₀.card=25 ∧ Q₁.card=25 ∧ Q₂.card=25 ∧ Q₃.card=25 ∧
    Disjoint Q₀ Q₁ ∧ Disjoint Q₀ Q₂ ∧ Disjoint Q₀ Q₃ ∧
    Disjoint Q₁ Q₂ ∧ Disjoint Q₁ Q₃ ∧ Disjoint Q₂ Q₃ ∧
    Q₀∪Q₁∪Q₂∪Q₃=univ.erase 0 := by decide +kernel

private def productSum (a b c d : ℤ) := a*b+a*c+a*d+b*c+b*d+c*d

private theorem deficit_total (A S T : Finset K) (sz : A.card=31)
    (s : S.card=25) (t : T.card=25) (sep : Disjoint S T) :
    total (fun p => (9-load A S p)*(9-load A T p))=4350 := by
  have expand (p : K×K) : (9-load A S p)*(9-load A T p)=
      (81-9*load A S p-9*load A T p)+load A S p*load A T p := by ring
  simp only [expand,total_add,total_sub,total_scale,total_const,first,mixed A S T sep]
  norm_num [s,t,sz,ZMod.card]

private theorem all_deficits (A : Finset K) (sz : A.card=31) :
    total (fun p => productSum (9-load A Q₀ p) (9-load A Q₁ p)
      (9-load A Q₂ p) (9-load A Q₃ p))=26100 := by
  obtain ⟨s₀,s₁,s₂,s₃,h₀₁,h₀₂,h₀₃,h₁₂,h₁₃,h₂₃,_⟩:=geometry
  simp only [productSum,total_add,deficit_total A _ _ sz s₀ s₁ h₀₁,
    deficit_total A _ _ sz s₀ s₂ h₀₂,deficit_total A _ _ sz s₀ s₃ h₀₃,
    deficit_total A _ _ sz s₁ s₂ h₁₂,deficit_total A _ _ sz s₁ s₃ h₁₃,
    deficit_total A _ _ sz s₂ s₃ h₂₃]
  norm_num

private theorem full_outside (A : Finset K) (u v : K) (nz : u≠0) (out : v∉A) :
    load A Q₀ (u,v)+load A Q₁ (u,v)+load A Q₂ (u,v)+load A Q₃ (u,v)=A.card := by
  obtain ⟨_,_,_,_,h₀₁,h₀₂,h₀₃,h₁₂,h₁₃,h₂₃,cover⟩:=geometry
  have add (S T : Finset K) (dis : Disjoint S T) :
      load A (S∪T) (u,v)=load A S (u,v)+load A T (u,v) := by
    simp only [load,sum_union dis]
  rw [←add _ _ h₀₁,←add _ _ (disjoint_union_left.mpr ⟨h₀₂,h₁₂⟩),
      ←add _ _ (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h₀₃,h₁₃⟩,h₂₃⟩),
      cover,load_card _ _ _ _ nz]
  have zeroAbsent : (0:K)∉pull A u v nz := by simpa only [mem_pull,mul_zero,zero_add] using out
  have same : univ.erase (0:K) ∩ pull A u v nz = pull A u v nz := by
    apply inter_eq_right.mpr
    intro x hx
    exact mem_erase.mpr ⟨fun h=>zeroAbsent (h ▸ hx),mem_univ _⟩
  rw [same]
  exact_mod_cast (show (pull A u v nz).card=A.card from card_map _)

private theorem deficit_cost {a b c d : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (sz : a+b+c+d=5) (none : ¬(a=5 ∨ b=5 ∨ c=5 ∨ d=5)) :
    4≤productSum a b c d := by
  have cost (z : ℤ) (pos : 0<z) (hi : z<5) : 4≤z*(5-z) := by
    nlinarith only [mul_nonneg (by omega : 0≤z-1) (by omega : 0≤4-z)]
  have some : 0<a ∨ 0<b ∨ 0<c ∨ 0<d := by omega
  unfold productSum
  rcases some with pos | pos | pos | pos
  · have h:=cost a pos (by omega)
    rw [show 5-a=b+c+d by omega] at h
    nlinarith only [h,mul_nonneg hb hc,mul_nonneg hb hd,mul_nonneg hc hd]
  · have h:=cost b pos (by omega)
    rw [show 5-b=a+c+d by omega] at h
    nlinarith only [h,mul_nonneg ha hc,mul_nonneg ha hd,mul_nonneg hc hd]
  · have h:=cost c pos (by omega)
    rw [show 5-c=a+b+d by omega] at h
    nlinarith only [h,mul_nonneg ha hb,mul_nonneg ha hd,mul_nonneg hb hd]
  · have h:=cost d pos (by omega)
    rw [show 5-d=a+b+c by omega] at h
    nlinarith only [h,mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb hc]

def Triple (a b c d : ℤ) : Prop :=
  (a=4 ∧ b=9 ∧ c=9 ∧ d=9) ∨ (a=9 ∧ b=4 ∧ c=9 ∧ d=9) ∨
  (a=9 ∧ b=9 ∧ c=4 ∧ d=9) ∨ (a=9 ∧ b=9 ∧ c=9 ∧ d=4)

/-- There are at least five possible centres outside A. -/
theorem triple_outside (A : Finset K) (sz : A.card=31)
    (cap : ∀u v : K, u≠0 → load A quarter (u,v)≤9)
    (discard : Finset K) (few : discard.card≤4) :
    ∃ u v : K, u≠0 ∧ v∉A ∧ v∉discard ∧
      Triple (load A Q₀ (u,v)) (load A Q₁ (u,v)) (load A Q₂ (u,v)) (load A Q₃ (u,v)) := by
  let occupied:=A∪discard
  have occupied_size : occupied.card≤35 := by
    have h:=card_union_le A discard
    dsimp [occupied]
    omega
  by_contra none
  have localCost (u v : K) (nz : u≠0) :
      (if v∈occupied then (0:ℤ) else 4) ≤
      productSum (9-load A Q₀ (u,v)) (9-load A Q₁ (u,v))
        (9-load A Q₂ (u,v)) (9-load A Q₃ (u,v)) := by
    have d₀ : 0≤9-load A Q₀ (u,v) := sub_nonneg.mpr (cap u v nz)
    have scaled (r : K) (nr : r≠0) : 0≤9-load A (dilate r quarter) (u,v) := by
      rw [load_dilate A quarter r nr u v]
      exact sub_nonneg.mpr (cap _ _ (mul_ne_zero nz nr))
    have d₁ : 0≤9-load A Q₁ (u,v) := scaled 2 (by decide)
    have d₂ : 0≤9-load A Q₂ (u,v) := scaled 4 (by decide)
    have d₃ : 0≤9-load A Q₃ (u,v) := scaled 8 (by decide)
    by_cases inside : v∈occupied
    · rw [if_pos inside]
      unfold productSum
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg d₀ d₁) (mul_nonneg d₀ d₂)) (mul_nonneg d₀ d₃))
        (mul_nonneg d₁ d₂)) (mul_nonneg d₁ d₃)) (mul_nonneg d₂ d₃)
    rw [if_neg inside]
    have absent : v∉A ∧ v∉discard := by simpa [occupied] using inside
    have sum:=full_outside A u v nz absent.1
    rw [sz] at sum
    apply deficit_cost d₀ d₁ d₂ d₃ (by omega)
    intro eq
    apply none
    refine ⟨u,v,nz,absent.1,absent.2,?_⟩
    unfold Triple
    omega
  have totalCost:=sum_le_sum (s:=(univ:Finset K).erase 0)
    (fun u hu => sum_le_sum (s:=(univ:Finset K)) (fun v _=>localCost u v (mem_erase.mp hu).1))
  change total (fun p : K×K => if p.2∈occupied then (0:ℤ) else 4) ≤ _ at totalCost
  rw [show (∑ u∈(univ:Finset K).erase 0, ∑ v : K,
    productSum (9-load A Q₀ (u,v)) (9-load A Q₁ (u,v)) (9-load A Q₂ (u,v)) (9-load A Q₃ (u,v))) =
    26100 from all_deficits A sz] at totalCost
  have count : (∑v : K,if v∈occupied then (0:ℤ) else 4)=4*(101-occupied.card) := by
    have step (v : K) : (if v∈occupied then (0:ℤ) else 4)=4-4*(if v∈occupied then 1 else 0) := by
      split <;> norm_num
    simp only [step,sum_sub_distrib,←mul_sum]
    simp [ZMod.card]
    <;> ring
  simp only [total,count,sum_const,card_erase_of_mem (mem_univ (0:K)),card_univ,ZMod.card,
    nsmul_eq_mul] at totalCost
  omega

#print axioms triple_outside

private theorem orient (A : Finset K) (u v : K) (nz : u≠0)
    (triple : Triple (load A Q₀ (u,v)) (load A Q₁ (u,v)) (load A Q₂ (u,v)) (load A Q₃ (u,v))) :
    ∃ r : K, r≠0 ∧ load A Q₀ (r,v)=9 ∧ load A Q₁ (r,v)=9 ∧
      load A Q₂ (r,v)=9 ∧ load A Q₃ (r,v)=4 := by
  have h2 : (2:K)≠0 := by decide
  have cyc : dilate 2 Q₀=Q₁ ∧ dilate 2 Q₁=Q₂ ∧ dilate 2 Q₂=Q₃ ∧ dilate 2 Q₃=Q₀ := by decide +kernel
  obtain ⟨c₀,c₁,c₂,c₃⟩:=cyc
  have rot (s : K) : load A Q₀ (s*2,v)=load A Q₁ (s,v) ∧
      load A Q₁ (s*2,v)=load A Q₂ (s,v) ∧ load A Q₂ (s*2,v)=load A Q₃ (s,v) ∧
      load A Q₃ (s*2,v)=load A Q₀ (s,v) :=
    ⟨by rw [←load_dilate A Q₀ 2 h2 s v,c₀],by rw [←load_dilate A Q₁ 2 h2 s v,c₁],
     by rw [←load_dilate A Q₂ 2 h2 s v,c₂],by rw [←load_dilate A Q₃ 2 h2 s v,c₃]⟩
  obtain ⟨a₀,a₁,a₂,a₃⟩:=rot u
  obtain ⟨b₀,b₁,b₂,b₃⟩:=rot (u*2)
  obtain ⟨c₀',c₁',c₂',c₃'⟩:=rot (u*2*2)
  rcases triple with h|h|h|h
  · refine ⟨u*2,mul_ne_zero nz h2,?_⟩
    simp [a₀,a₁,a₂,a₃,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · refine ⟨u*2*2,mul_ne_zero (mul_ne_zero nz h2) h2,?_⟩
    simp [b₀,b₁,b₂,b₃,a₀,a₁,a₂,a₃,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · refine ⟨u*2*2*2,mul_ne_zero (mul_ne_zero (mul_ne_zero nz h2) h2) h2,?_⟩
    simp [c₀',c₁',c₂',c₃',b₀,b₁,b₂,b₃,a₀,a₁,a₂,a₃,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · exact ⟨u,nz,h⟩

/-- An unrestricted 31-set either reaches ten fourth powers after an affine
change of variables or reduces to this single four-coset occupancy pattern. -/
theorem normalize (A : Finset K) (sz : A.card=31) :
    ∃ u v : K, ∃ nz : u≠0, let B:=pull A u v nz
      10≤(Q₀∩B).card ∨ (0∉B ∧ (Q₀∩B).card=9 ∧ (Q₁∩B).card=9 ∧
      (Q₂∩B).card=9 ∧ (Q₃∩B).card=4) := by
  by_cases dense : ∃u v : K,∃ nz : u≠0,10≤(Q₀∩pull A u v nz).card
  · obtain ⟨u,v,nz,h⟩:=dense
    exact ⟨u,v,nz,Or.inl h⟩
  have cap (u v : K) (nz : u≠0) : load A quarter (u,v)≤9 := by
    rw [load_card _ _ _ _ nz]
    have h : ¬10≤(quarter∩pull A u v nz).card := fun yes=>dense ⟨u,v,nz,yes⟩
    omega
  obtain ⟨u,v,nz,absent,_,found⟩:=triple_outside A sz cap ∅ (by decide)
  obtain ⟨r,nr,g₀,g₁,g₂,g₃⟩:=orient A u v nz found
  refine ⟨r,v,nr,Or.inr ⟨?_,?_,?_,?_,?_⟩⟩
  · simpa only [mem_pull,mul_zero,zero_add] using absent
  · rw [load_card _ _ _ _ nr] at g₀
    exact_mod_cast g₀
  · rw [load_card _ _ _ _ nr] at g₁
    exact_mod_cast g₁
  · rw [load_card _ _ _ _ nr] at g₂
    exact_mod_cast g₂
  · rw [load_card _ _ _ _ nr] at g₃
    exact_mod_cast g₃

#print axioms normalize
end Erdos142QuarterPeaks
