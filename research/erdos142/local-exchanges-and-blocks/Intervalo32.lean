import Certificado32
import JanelaDupla

/-! Table-free upper bounds for the interval of length 32 and the cyclic group of size 101. -/
namespace Erdos142Interval32
open Erdos142Cyclic101 Erdos142Periodic Erdos142Transfer
set_option maxRecDepth 12000

private theorem encode {n : ℕ} (S : Finset ℕ) (sub : S ⊆ Finset.range n) :
    ∃ b ∈ masks n S.card, ∀ j : ℕ, b.testBit j=true ↔ j∈S := by
  induction n generalizing S with
  | zero =>
    have emp : S=∅ := Finset.subset_empty.mp (by simpa using sub)
    subst S
    exact ⟨0,by simp [masks],by simp⟩
  | succ n ih =>
    by_cases empty : S=∅
    · subst S
      exact ⟨0,by simp [masks],by simp⟩
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    let k := S.card-1
    have card : S.card=k+1 := by dsimp [k]; omega
    have limit := Finset.card_le_card sub
    rw [Finset.card_range] at limit
    have enough : ¬n<k := by omega
    by_cases hn : n∈S
    · let T := S.erase n
      have subT : T ⊆ Finset.range n := by
        intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        have := Finset.mem_range.mp (sub mem)
        exact Finset.mem_range.mpr (by omega)
      have cardT : T.card=k := Finset.card_erase_of_mem hn
      obtain ⟨b,hb,bits⟩ := ih T subT
      rw [cardT] at hb
      refine ⟨b ||| 2^n,?_,?_⟩
      · rw [card,masks,if_neg enough,List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)
      · intro j
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
          bits,T,Finset.mem_erase]
        constructor
        · rintro (⟨_,mem⟩ | eq)
          · exact mem
          · exact eq ▸ hn
        · intro mem
          by_cases eq : j=n
          · exact Or.inr eq.symm
          · exact Or.inl ⟨eq,mem⟩
    · have lower : S ⊆ Finset.range n := by
        intro j hj
        have lt := Finset.mem_range.mp (sub hj)
        have ne : j≠n := fun eq => hn (eq ▸ hj)
        exact Finset.mem_range.mpr (by omega)
      obtain ⟨b,hb,bits⟩ := ih S lower
      refine ⟨b,?_,bits⟩
      rw [card,masks,if_neg enough,List.mem_append]
      exact Or.inl (card ▸ hb)

/-- Every mask supported on a translate of an ordinary free set passes the bit test. -/
private theorem clean_of_supported {S : Finset ℕ} (free : (S:Set ℕ).IsAPOfLengthFree 4)
    (base n b : ℕ) (supported : ∀ j : ℕ, b.testBit j=true → base+j ∈ S) :
    clean n b = true := by
  apply List.all_eq_true.mpr
  intro z _
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro a
  rw [Nat.zero_testBit]
  let d := z+1
  by_contra! bad
  have on : (((b &&& (b >>> d) &&& (b >>> (2*d)) &&& (b >>> (3*d))).testBit a))=true := by
    cases eq : (b &&& (b >>> d) &&& (b >>> (2*d)) &&& (b >>> (3*d))).testBit a <;> simp_all [d]
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at on
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := on
  have fail := (lift_free_iff (k:=4) (by decide) _).2 free
  apply fail
  refine ⟨(base:ℤ)+a,d,by dsimp [d]; omega,?_⟩
  intro i lo hi
  interval_cases i
  · exact ⟨base+a,supported _ h0,by push_cast; ring⟩
  · exact ⟨base+(d+a),supported _ h1,by push_cast; ring⟩
  · exact ⟨base+(2*d+a),supported _ h2,by push_cast; ring⟩
  · exact ⟨base+(3*d+a),supported _ h3,by push_cast; ring⟩

private def half (S : Finset ℕ) (base : ℕ) :=
  (Finset.range 16).filter (fun j => base+j∈S)

private theorem pick {S : Finset ℕ} (free : (S:Set ℕ).IsAPOfLengthFree 4)
    {base k : ℕ} (enough : k≤(half S base).card) :
    ∃ b ∈ candidates k, ∀ j : ℕ, b.testBit j=true → base+j∈S := by
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨b,hb,bits⟩ := encode T (Finset.Subset.trans sub (Finset.filter_subset _ _))
  have supp (j : ℕ) (hj : b.testBit j=true) : base+j∈S :=
    (Finset.mem_filter.mp (sub ((bits j).1 hj))).2
  exact ⟨b,List.mem_filter.mpr ⟨card ▸ hb,clean_of_supported free base 16 b supp⟩,supp⟩

private theorem joined {S : Finset ℕ} (free : (S:Set ℕ).IsAPOfLengthFree 4) (b c : ℕ)
    (left : ∀ j : ℕ, b.testBit j=true → 1+j∈S)
    (right : ∀ j : ℕ, c.testBit j=true → 17+j∈S) :
    clean 32 (joinHalves b c)=true := by
  apply clean_of_supported free 1
  intro j h
  simp only [joinHalves,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨large,h⟩
  · exact left j h
  · have := right (j-16) h
    rwa [show 17+(j-16)=1+j by omega] at this

/-- The upper bound from the interval table at n = 32 is rederived in the kernel. -/
theorem interval_32 : Set.IsAPOfLengthFree.maxCard 4 32 ≤ 18 := by
  apply csSup_le'
  rintro n ⟨S,sub,free,rfl⟩
  have split : (half S 1).card + (half S 17).card = S.card := by
    let A := (half S 1).image (1+·)
    let B := (half S 17).image (17+·)
    have union : A∪B=S := by
      ext x
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hj).2
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hj).2
      · intro h
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (sub h)
        apply Finset.mem_union.mpr
        by_cases stop : x<17
        · left
          apply Finset.mem_image.mpr
          use x-1
          have eq : 1+(x-1)=x := by omega
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),eq.symm ▸ h⟩,eq⟩
        · right
          apply Finset.mem_image.mpr
          use x-17
          have eq : 17+(x-17)=x := by omega
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),eq.symm ▸ h⟩,eq⟩
    have disjoint : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hy
      have small := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change 17+j=1+i at eq
      omega
    have cardA : A.card=(half S 1).card :=
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    have cardB : B.card=(half S 17).card :=
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    calc
      _ = A.card+B.card := by rw [cardA,cardB]
      _ = (A∪B).card := (Finset.card_union_of_disjoint disjoint).symm
      _ = S.card := congrArg Finset.card union
  have max16 (base : ℕ) : (half S base).card≤10 := by
    by_contra! h
    obtain ⟨b,hb,_⟩ := pick free (k:=11) h
    rw [eleven_empty] at hb
    exact List.not_mem_nil hb
  have lmax := max16 1
  have rmax := max16 17
  by_contra! goal
  by_cases left : 10≤(half S 1).card
  · obtain ⟨b,hb,left⟩ := pick free left
    obtain ⟨c,hc,right⟩ := pick free (k:=9) (base:=17) (by omega)
    have pair := List.all_eq_true.mp (List.all_eq_true.mp pairs_excluded b hb) c hc
    simp [incompatible,joined free b c left right] at pair
  · obtain ⟨c,hc,left⟩ := pick free (k:=9) (base:=1) (by omega)
    obtain ⟨b,hb,right⟩ := pick free (k:=10) (base:=17) (by omega)
    have pair := List.all_eq_true.mp (List.all_eq_true.mp pairs_excluded b hb) c hc
    simp [incompatible,joined free c b left right] at pair

/-- A fully self-contained cyclic upper bound, independent of the table at n = 140. -/
theorem upper_51 {D : Finset ℤ} (sub : D ⊆ residues) (cyc : CyclicFree 4 101 (D : Set ℤ)) :
    D.card≤51 := by
  by_contra! large
  obtain ⟨T,hT,size⟩ := Finset.exists_subset_card_eq (show 52≤D.card by omega)
  have free : CyclicFree 4 101 (T : Set ℤ) := by
    rintro ⟨a,d,al,au,dl,du,run⟩
    exact cyc ⟨a,d,al,au,dl,du,fun j jl ju => hT (run j jl ju)⟩
  have bound := two_window_inequality (Finset.Subset.trans hT sub) free 32 18 (by decide) interval_32
  rw [size] at bound
  norm_num at bound

#print axioms interval_32
#print axioms upper_51
end Erdos142Interval32
