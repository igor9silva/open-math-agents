import ReparoExatoPorCadeias

/-! All optimal repairs for a single step. The chosen offsets are weakly
decreasing exactly across adjacent blocks which share a restored center. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 1800000

def chosen (p : ℕ) (J : Finset ℕ) (u : ℕ→ℕ) := (blocks J).image (fun k => k*p+u k)
def inRange (p : ℕ) (J : Finset ℕ) (u : ℕ→ℕ) := ∀ k∈blocks J,0<u k ∧ u k<p
def compatible (J : Finset ℕ) (u : ℕ→ℕ) := ∀ j∈J,u (j+1)≤u j

private theorem index_eq {p k h : ℕ} (small : h<p) : (k*p+h)/p=k := by
  apply Nat.div_eq_of_lt_le (by omega)
  rw [Nat.add_mul,Nat.one_mul];omega

theorem card_chosen {p : ℕ} {J : Finset ℕ} {u : ℕ→ℕ} (bounds : inRange p J u) :
    (chosen p J u).card=J.card+(ends J).card := by
  rw [←count_blocks,chosen]
  apply card_image_of_injOn
  intro a ha b hb eq
  have same := congrArg (fun y => y/p) eq
  change (a*p+u a)/p=(b*p+u b)/p at same
  simpa only [index_eq (bounds a ha).2,index_eq (bounds b hb).2] using same

theorem chosen_iff {p : ℕ} {J : Finset ℕ} {u : ℕ→ℕ} (bounds : inRange p J u) :
    Repairs p J (chosen p J u) ↔ compatible J u := by
  constructor
  · intro hits j hj
    have lo : j∈blocks J := mem_union_left _ hj
    have hi : j+1∈blocks J := mem_union_right _ (mem_image_of_mem _ hj)
    have ll:=bounds j lo
    have rr:=bounds (j+1) hi
    by_contra! bad
    let s := j*p+u j+1
    have a : s≤(j+1)*p := by dsimp [s];rw [Nat.add_mul,Nat.one_mul];omega
    have b : (j+1)*p<s+p := by dsimp [s];rw [Nat.add_mul,Nat.one_mul];omega
    obtain ⟨y,hy,lower,upper⟩:=(hits j hj).2 s a b
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hy
    have kk:=bounds k hk
    dsimp only [s] at lower upper
    rcases lt_trichotomy k j with before|rfl|after
    · have stop:=Nat.mul_le_mul_right p (show k+1≤j by omega)
      rw [Nat.add_mul,Nat.one_mul] at stop
      omega
    · omega
    · rcases eq_or_lt_of_le (show j+1≤k by omega) with same|beyond
      · subst k;rw [Nat.add_mul,Nat.one_mul] at upper;omega
      · have start:=Nat.mul_le_mul_right p (show j+2≤k by omega)
        rw [Nat.add_mul] at start
        omega
  · intro decrease j hj
    have lmem : j∈blocks J := mem_union_left _ hj
    have rmem : j+1∈blocks J := mem_union_right _ (mem_image_of_mem _ hj)
    have ll:=bounds j lmem
    have rr:=bounds (j+1) rmem
    constructor
    · intro inside
      obtain ⟨k,hk,equal⟩:=mem_image.mp inside
      have uk:=bounds k hk
      have modEq:=congrArg (fun y => y%p) equal
      simp only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt uk.2] at modEq
      omega
    · intro s lower upper
      have left : j*p+u j∈chosen p J u := mem_image_of_mem _ lmem
      have right : (j+1)*p+u (j+1)∈chosen p J u := mem_image_of_mem _ rmem
      have step:=decrease j hj
      rw [Nat.add_mul,Nat.one_mul] at lower upper right
      by_cases first : s≤j*p+u j
      · exact ⟨_,left,first,by omega⟩
      · exact ⟨_,right,by omega,by omega⟩

/-- Every minimizer, including those using more than one repair column,
has a single offset in each adjacent block. These offsets may change
independently between runs. -/
theorem all_minimizers {p : ℕ} (hp : 2≤p) (J H : Finset ℕ) :
    (Repairs p J H ∧ H.card=J.card+(ends J).card) ↔
    ∃ u:ℕ→ℕ,inRange p J u ∧ compatible J u ∧ H=chosen p J u := by
  classical
  constructor
  · rintro ⟨hits,size⟩
    let y (k : ℕ) := if hk : k∈blocks J then Classical.choose (forced_block hp hits hk) else 0
    have occupied (k : ℕ) (hk : k∈blocks J) : y k∈H ∧ k*p<y k ∧ y k<(k+1)*p := by
      simpa only [y,dif_pos hk] using Classical.choose_spec (forced_block hp hits hk)
    let u (k : ℕ) := y k-k*p
    have coords (k : ℕ) (hk : k∈blocks J) : k*p+u k=y k := by
      have inside:=occupied k hk
      dsimp [u];omega
    have bounded : inRange p J u := by
      intro k hk
      obtain ⟨_,lo,hi⟩:=occupied k hk
      rw [Nat.add_mul,Nat.one_mul] at hi
      dsimp [u];omega
    have sub : chosen p J u⊆H := by
      intro x hx
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hx
      rw [coords k hk]
      exact (occupied k hk).1
    have same := eq_of_subset_of_card_le sub ((card_chosen bounded).symm ▸ size.le)
    exact ⟨u,bounded,(chosen_iff bounded).mp (same ▸ hits),same.symm⟩
  · rintro ⟨u,bounds,weak,rfl⟩
    exact ⟨(chosen_iff bounds).mpr weak,card_chosen bounds⟩

#print axioms chosen_iff
#print axioms all_minimizers
end Erdos142ChainRepair
