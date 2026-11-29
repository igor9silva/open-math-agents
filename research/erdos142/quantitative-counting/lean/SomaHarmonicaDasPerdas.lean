import PerdaMediaPontual

/-! Sum the pointwise excess with its natural harmonic weight. The reference
length can be translated: the Rankin estimate depends only on the number
of intervening dyadic scales. -/
namespace Erdos142MeanLoss
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142Counting
  Erdos142ContainerFamilies Erdos142DyadicGrid Erdos142NearScale Erdos142TranslatedBlocks
open scoped Topology BigOperators
set_option maxHeartbeats 2100000

noncomputable def shell (k j : ℕ) := ∑ n ∈ Ico (2^j) (2^(j+1)), excess k n/(n:ℝ)
noncomputable def band (k S M : ℕ) := ∑ n ∈ Ico (2^S) (2^(S+M)), excess k n/(n:ℝ)

theorem by_shells (k S M : ℕ) : band k S M=∑ i∈range M,shell k (S+i) := by
  induction M with
  | zero => simp [band]
  | succ i ih =>
    rw [sum_range_succ,←ih]
    unfold band shell
    exact (sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : S≤S+i))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : S+i≤S+(i+1)))).symm

theorem shell_le {k j : ℕ} {x : ℝ} (hx : 0≤x) (h : ∀ n∈Ico (2^j) (2^(j+1)),excess k n≤x) :
    shell k j ≤ x := by
  calc
    _ ≤ ∑ _n∈Ico (2^j) (2^(j+1)),x/(2:ℝ)^j := by
      apply sum_le_sum
      intro n hn
      have base : (2:ℝ)^j≤n := by exact_mod_cast (mem_Ico.mp hn).1
      exact (div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg n)).trans
        (div_le_div_of_nonneg_left hx (by positivity) base)
    _ = x := by
      have num : (Ico (2^j) (2^(j+1)):Finset ℕ).card=2^j := by rw [Nat.card_Ico,pow_succ]; omega
      rw [sum_const,num,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp

theorem sum_changes {k t : ℕ} (hk : 3≤k) (ht : 2^t<k) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ S U w : ℕ,
      (∑ i∈range U,changeIn k (S+i) w)≤w*(A+B*(U:ℝ)^(1/((t:ℝ)+1))) := by
  obtain ⟨A,B,pa,pb,win⟩ := RankinWindows.window_bound hk ht (by decide : 2≤2)
  refine ⟨A,B,pa,pb,?_⟩
  intro S U w
  let a (i : ℕ) := log (D k 2 (S+i))
  have ends (i : ℕ) (_ : i∈range w) : a i-a (U+i)≤A+B*(U:ℝ)^(1/((t:ℝ)+1)) := by
    have raw := win (S+i) U
    rw [←identity hk (by decide),←identity hk (by decide),show S+i+U=S+(U+i) by omega] at raw
    change -a (U+i)- -a i ≤ _ at raw
    linarith
  calc
    _ = ∑ i∈range U,(a i-a (i+w)) := by simp only [a,changeIn,Nat.add_assoc]
    _ = _ := weighted_telescope a U w
    _ ≤ _ := by simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum ends

theorem finite_band {k t : ℕ} (hk : 3≤k) (ht : 2^t<k) :
    ∃ C A B : ℝ, 1≤C ∧ 0≤A ∧ 0≤B ∧ ∀ S M s : ℕ, threshold k 1≤ s → S+M≤2^s →
    band k S M ≤ C*(span k s:ℝ)+(C+20*exp 1)*(1+(2*(span k s:ℝ)+1)*(A+B*(M:ℝ)^(1/((t:ℝ)+1)))) := by
  obtain ⟨C,one,uniform⟩ := bounded_excess hk
  obtain ⟨A,B,pa,pb,pay⟩ := sum_changes hk ht
  refine ⟨C,A,B,one,pa,pb,?_⟩
  intro S M s ready cover
  let H := span k s
  let F := C+20*exp 1
  let α := 1/((t:ℝ)+1)
  have cp : 0≤C := by linarith
  have fp : 0≤F := by dsimp [F]; positivity
  have ap : 0≤α := by dsimp [α]; positivity
  have Xp : 0≤A+B*(M:ℝ)^α := by positivity
  have coarse (j : ℕ) : shell k j≤C := shell_le cp (fun n hn => (uniform
    ((Nat.two_pow_pos j).trans_le (mem_Ico.mp hn).1)).2)
  have coarseSum (len : ℕ) : (∑ i∈range len,shell k (S+i))≤len*C := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range len) (fun i _ => coarse (S+i))
  rw [by_shells]
  change _ ≤ C*(H:ℝ)+F*(1+(2*(H:ℝ)+1)*(A+B*(M:ℝ)^α))
  by_cases short : M≤H
  · have h : (M:ℝ)≤H := by exact_mod_cast short
    have e := (coarseSum M).trans (mul_le_mul_of_nonneg_right h cp)
    linarith only [e,mul_comm (H:ℝ) C,mul_nonneg fp (by positivity : 0≤1+(2*(H:ℝ)+1)*(A+B*(M:ℝ)^α))]
  · let U := M-H
    have de : M=H+U := by dsimp [U]; omega
    have u_le : U≤M := Nat.sub_le .. 
    have item (i : ℕ) (hi : i∈range U) :
        shell k (S+(H+i)) ≤ F*(rate s+changeIn k (S+i) (2*H+1)) := by
      apply shell_le (mul_nonneg fp (add_nonneg (by dsimp [rate]; positivity) (change_nonnegative hk _ _)))
      intro n hn
      obtain ⟨low,high⟩ := mem_Ico.mp hn
      have np := (Nat.two_pow_pos _).trans_le low
      have lev := Nat.log_eq_of_pow_le_of_lt_pow low high
      have jj : Nat.log 2 n=(S+i)+span k s := by rw [lev]; change S+(H+i)=S+i+H; omega
      have q : levelPlus n≤2^s := by
        unfold levelPlus; rw [lev]
        have hh := mem_range.mp hi
        omega
      exact linear_cost hk one (uniform np).2 ready jj q np
    have total := sum_le_sum item
    simp only [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at total
    have cheap : (U:ℝ)*rate s≤1 := by
      have rr : (U:ℝ)≤(2:ℝ)^s := by exact_mod_cast (u_le.trans ((Nat.le_add_left M S).trans cover))
      unfold rate
      rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr rr
    have grow : (U:ℝ)^α≤(M:ℝ)^α := Real.rpow_le_rpow (by positivity) (by exact_mod_cast u_le) ap
    have paid := (pay S U (2*H+1)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left grow pb)) (by positivity))
    push_cast at paid
    have endcost := mul_le_mul_of_nonneg_left (add_le_add cheap paid) fp
    conv_lhs => rw [de,sum_range_add]
    calc
      _ ≤ (H:ℝ)*C+F*(1+(2*(H:ℝ)+1)*(A+B*(M:ℝ)^α)) :=
        add_le_add (coarseSum H) (total.trans endcost)
      _ = _ := by ring

#print axioms finite_band
end Erdos142MeanLoss
