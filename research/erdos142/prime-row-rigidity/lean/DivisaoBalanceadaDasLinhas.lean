import ConcentracaoEmUmaColuna

/-! At each stage cut the ordered exceptional rows at a median. Completing
both columns at the cut costs at most the sum of the two deficits. Thus the
number of multiplicative losses is logarithmic in the initial row excess. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 1900000

theorem median_exception {p u v k : ℕ} {H : Finset ℕ} (kp : 0 < k)
    (lower : k ≤ (exceptions p H u v).card) (upper : (exceptions p H u v).card < 2*k) :
    ∃ m,u ≤ m ∧ m < v ∧ (exceptions p H u m).card < k ∧ (exceptions p H (m+1) v).card < k := by
  classical
  let E := exceptions p H u v
  let h := E.orderIsoOfFin rfl
  let mid : Fin E.card := ⟨k-1,by change k-1 < (exceptions p H u v).card;omega⟩
  let f (i : Fin E.card) := (h i).val
  let m := f mid
  have ins : m∈E := (h mid).property
  obtain ⟨um,mv⟩ := mem_Ico.mp (mem_filter.mp ins).1
  have emb : StrictMono f := fun _ _ lt => h.strictMono lt
  have source {z : ℕ} (hz : z∈E) : ∃ i,f i=z := ⟨h.symm ⟨z,hz⟩,congrArg Subtype.val (h.apply_symm_apply _)⟩
  have left : exceptions p H u m ⊆ (Iio mid).image f := by
    intro z hz;obtain ⟨inside,exc⟩ := mem_filter.mp hz;obtain ⟨lo,high⟩ := mem_Ico.mp inside
    obtain ⟨i,eq⟩ := source (z:=z) (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,exc⟩)
    exact mem_image.mpr ⟨i,mem_Iio.mpr (emb.lt_iff_lt.mp (by change f i < m;omega)),eq⟩
  have right : exceptions p H (m+1) v ⊆ (Ioi mid).image f := by
    intro z hz;obtain ⟨inside,exc⟩ := mem_filter.mp hz;obtain ⟨lo,high⟩ := mem_Ico.mp inside
    obtain ⟨i,eq⟩ := source (z:=z) (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,high⟩,exc⟩)
    exact mem_image.mpr ⟨i,mem_Ioi.mpr (emb.lt_iff_lt.mp (by change m < f i;omega)),eq⟩
  have a := (card_le_card left).trans card_image_le
  have b := (card_le_card right).trans card_image_le
  rw [Fin.card_Iio] at a;rw [Fin.card_Ioi] at b
  change _ ≤ k-1 at a;change _ ≤ (exceptions p H u v).card-1-(k-1) at b
  exact ⟨m,um,mv,by omega,by omega⟩

theorem two_approximate_bands {p N R J u m v b g T : ℕ} {H : Finset ℕ}
    (bound : BandFee p N R T) (um : u ≤ m) (mv : m < v) (vR : v ≤ R)
    (hit : hits p N H) (budget : H.card ≤ R+J) (bl : 1 ≤ b) (bp : b ≤ p)
    (gl : 1 ≤ g) (gp : g ≤ p) (distinct : b ≠ g) :
    let B := (missing p H b u m).card+(missing p H g (m+1) v).card
    min (m-u) (v-(m+1)) ≤ 4*(B+J+4)+2*(B+J+2)*T := by
  classical
  let S := missing p H b u m
  let H' := H ∪ S.image (fun i => i*p+b)
  have sub : H ⊆ H' := subset_union_left
  have augmented : hits p N H' := by
    intro d hd;obtain ⟨i,ip,hi⟩ := hit _ hd;exact ⟨i,ip,sub hi⟩
  have cap : H'.card ≤ R+(J+S.card) := by
    have c := card_union_le H (S.image (fun i => i*p+b))
    have d : (S.image (fun i => i*p+b)).card ≤ S.card := card_image_le
    dsimp only [H'];omega
  have full (i : ℕ) (ui : u ≤ i) (im : i < m) : i*p+b∈H' := by
    by_cases exists_ : i*p+b∈H
    · exact sub exists_
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨ui,im⟩,exists_⟩))
  have less : missing p H' g (m+1) v ⊆ missing p H g (m+1) v := by
    intro i hi;obtain ⟨ins,ne⟩ := mem_filter.mp hi;exact mem_filter.mpr ⟨ins,fun h => ne (sub h)⟩
  have sizes := card_le_card less
  have cmp := near_band_bound bound um mv vR augmented cap bl bp gl gp distinct full
  dsimp only at cmp ⊢
  have lift := Nat.mul_le_mul_right T (show 2*((missing p H' g (m+1) v).card+(J+S.card)+2) ≤ 2*(S.card+(missing p H g (m+1) v).card+J+2) by omega)
  dsimp only [S] at *;omega

theorem balanced_concentration {p N R J t T n : ℕ} {H : Finset ℕ} (prime : p.Prime) (Rp : R=p-1)
    (fits : R*p ≤ N) (hit : hits p N H) (budget : H.card ≤ R+J) (root : p ≤ t*t)
    (bound : BandFee p N R T) (height : J < 2^n) :
    let W := 8*(t+(J+1)+1)+J+4
    ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c 0 R).card+W ≤ (16*(T+1))^n*(2*W) := by
  classical
  let Q := 8*(t+(J+1)+1)
  let W := Q+J+4
  let K := 16*(T+1)
  have pp := prime.two_le
  have k1 : 1 ≤ K := by dsimp [K];omega
  have w1 : 1 ≤ W := by dsimp [W];omega
  have space : p*(p-1) ≤ N := by simpa [Rp,Nat.mul_comm] using fits
  have regular {u v : ℕ} (uv : u ≤ v) (vR : v ≤ R) (zero : (exceptions p H u v).card=0) :
      ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c u v).card ≤ Q := by
    by_cases small : v-u < Q
    · exact ⟨1,le_rfl,by omega,(missing_length ..).trans small.le⟩
    · have loc := (Nat.mul_le_mul_right p (show u+(v-u) ≤ R by omega)).trans fits
      have eq : exceptions p H u v=∅ := card_eq_zero.mp zero
      have singleton (i : ℕ) (iv : i < v-u) : (rowHoles p (u+i) H).card=1 := by
        by_contra bad
        have mem : u+i∈exceptions p H u v := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,bad⟩
        simp [eq] at mem
      obtain ⟨c,c1,cp,full⟩ := actual_long_column (u:=u) (L:=v-u) prime.pos loc space hit
        (show H.card ≤ p+(J+1)-2 by omega) root (show 8*(t+(J+1)+1) ≤ v-u by omega) singleton
      have actual (i : ℕ) (ui : u ≤ i) (iv : i<v) : i*p+c∈H := by
        simpa only [Nat.add_sub_of_le ui] using full (i-u) (by omega)
      exact ⟨c,c1,cp,by rw [no_missing actual,card_empty];omega⟩
  have each (h : ℕ) : ∀ u v,u ≤ v → v ≤ R → (exceptions p H u v).card < 2^h →
      ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c u v).card+W ≤ K^h*(2*W) := by
    induction h with
    | zero =>
      intro u v uv vR size
      simp only [pow_zero] at *
      obtain ⟨c,c1,cp,small⟩ := regular uv vR (by omega)
      exact ⟨c,c1,cp,by rw [one_mul];dsimp only [W];omega⟩
    | succ h ih =>
      intro u v uv vR size
      let U := K^h*(2*W)
      have next : K^(h+1)*(2*W)=K*U := by dsimp only [U];rw [pow_succ];ring
      rw [next]
      by_cases lower : (exceptions p H u v).card < 2^h
      · obtain ⟨c,c1,cp,old⟩ := ih u v uv vR lower
        exact ⟨c,c1,cp,old.trans (by change U ≤ K*U;simpa only [one_mul] using Nat.mul_le_mul_right U k1)⟩
      · rw [pow_succ] at size
        obtain ⟨m,um,mv,lc,rc⟩ := median_exception (by positivity : 0 < 2^h) (by omega) (by omega : (exceptions p H u v).card < 2*2^h)
        obtain ⟨b,bl,bp,boundL⟩ := ih u m um (by omega) lc
        obtain ⟨g,gl,gp,boundR⟩ := ih (m+1) v (by omega) vR rc
        let A := (missing p H b u m).card
        let B := (missing p H g (m+1) v).card
        change A+W ≤ U at boundL;change B+W ≤ U at boundR
        have total : A+B+2*W ≤ 2*U := by omega
        have jW : J+4 ≤ W := by dsimp only [W];omega
        have cutB := missing_split (p:=p) (c:=b) (u:=u) (m:=m) (v:=v) (H:=H)
        have cutG := missing_split (p:=p) (c:=g) (u:=u) (m:=m) (v:=v) (H:=H)
        change _ ≤ A+1+_ at cutB;change _ ≤ _+1+B at cutG
        by_cases same : b=g
        · subst g
          have fee : 2*U ≤ K*U := Nat.mul_le_mul_right _ (by dsimp [K];omega)
          exact ⟨b,bl,bp,by dsimp only [A,B] at *;omega⟩
        · have meet := two_approximate_bands bound um mv vR hit budget bl bp gl gp same
          change min (m-u) (v-(m+1)) ≤ 4*(A+B+J+4)+2*(A+B+J+2)*T at meet
          have paid {C : ℕ} (fee : C ≤ A+B+1+min (m-u) (v-(m+1))) : C+W ≤ K*U := by
            have mul := Nat.mul_le_mul_right T (show A+B+J+2 ≤ 2*U by omega)
            dsimp only [K];nlinarith only [fee,meet,jW,total,w1,mul,Nat.zero_le (U*T)]
          by_cases leftSmall : m-u ≤ v-(m+1)
          · exact ⟨g,gl,gp,paid (by rw [min_eq_left leftSmall];have := missing_length p g u m H;omega)⟩
          · exact ⟨b,bl,bp,paid (by rw [min_eq_right (by omega)];have := missing_length p b (m+1) v H;omega)⟩
  exact each n 0 R (by omega) le_rfl ((exceptional_budget prime.pos fits hit budget).trans_lt height)

#print axioms balanced_concentration
end Erdos142PrimeRigidity
