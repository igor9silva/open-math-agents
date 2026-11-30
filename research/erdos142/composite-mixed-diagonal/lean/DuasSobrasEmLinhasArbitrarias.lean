import DistribuicaoDasDuasSobras

/-! Locate the two surplus holes in a rectangle with an arbitrary final partial row. -/
namespace Erdos142CompositeFinite
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142DomainProof
set_option maxHeartbeats 2600000

theorem row_within_width {p R w x : ℕ} (pp : 0<p) (wp : w≤p) (inside : x∈Icc 1 (R*p+w)) : row p x ≤ R := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp inside
  have bound := ((row_iff (i:=row p x) (by omega : 0<p) lo).mp rfl).1
  by_contra! large
  have q := Nat.mul_le_mul_right p large
  rw [Nat.succ_mul] at q;omega


theorem allocate {p R w : ℕ} {H : Finset ℕ} (pp : 0<p) (wp : w≤p)
    (fit : H⊆Icc 1 (R*p+w)) (hit : hits p (R*p+w) H) (count : H.card=R+2) :
    ∃ a b,a ≤ b ∧ b ≤ R ∧ ∀ i,(rowHoles p i H).card ≤ rowQuota R a b i := by
  classical
  have nonempty (i : ℕ) (m : i∈range R) :=
    row_nonempty (by omega : 0<p) (Nat.le_add_right (R*p) w) (mem_range.mp m) hit
  let f (i : ℕ) := if m : i∈range R then (nonempty i m).choose else 0
  have data (i : ℕ) (m : i∈range R) : f i∈H ∧ row p (f i)=i := by
    have site : f i∈rowHoles p i H := by dsimp only [f];rw [dif_pos m];exact (nonempty i m).choose_spec
    rwa [row_filter (by omega : 0<p) fit,mem_filter] at site
  let B := (range R).image f
  have sub : B⊆H := by intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx;exact (data i hi).1
  have size : B.card=R := by
    change ((range R).image f).card=R
    rw [card_image_of_injOn,card_range]
    intro i hi v hv eq
    rw [←(data i hi).2,eq,(data v hv).2]
  have eq := card_sdiff_add_card_eq_card sub
  have two : (H \ B).card=2 := by omega
  obtain ⟨y,z,yz,pair⟩ := card_eq_two.mp two
  have H_eq : H=insert y (insert z B) := by
    rw [←sdiff_union_of_subset sub,pair];simp
  have yh : y∈H := H_eq ▸ mem_insert_self ..
  have zh : z∈H := H_eq ▸ mem_insert_of_mem (mem_insert_self ..)
  have ycap := row_within_width pp wp (fit yh)
  have zcap := row_within_width pp wp (fit zh)
  have B_count (i : ℕ) : (B.filter (fun x => row p x=i)).card ≤ (if i<R then 1 else 0) := by
    by_cases ir : i<R
    · have ss : B.filter (fun x => row p x=i) ⊆ {f i} := by
        intro x hx;obtain ⟨m,rr⟩ := mem_filter.mp hx
        obtain ⟨a,ga,rfl⟩ := mem_image.mp m
        rw [(data a ga).2] at rr;exact mem_singleton.mpr (congrArg f rr)
      simpa [ir] using card_le_card ss
    · have emp : B.filter (fun x => row p x=i)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro x hx
        obtain ⟨m,rr⟩ := mem_filter.mp hx;obtain ⟨a,ga,rfl⟩ := mem_image.mp m
        rw [(data a ga).2] at rr;exact ir (rr ▸ mem_range.mp ga)
      simp [emp,ir]
  have extra (i u : ℕ) (T : Finset ℕ) :
      ((insert u T).filter (fun x => row p x=i)).card ≤
        (T.filter (fun x => row p x=i)).card+(if row p u=i then 1 else 0) := by
    by_cases h : row p u=i
    · simpa [filter_insert,h] using card_insert_le u (T.filter (fun x => row p x=i))
    · simp [filter_insert,h]
  have score (i : ℕ) := calc
    (rowHoles p i H).card = ((insert y (insert z B)).filter (fun x => row p x=i)).card := by rw [row_filter (by omega : 0<p) fit,H_eq]
    _ ≤ _ := extra i y (insert z B)
  have bound (i : ℕ) : (rowHoles p i H).card ≤ rowQuota R (row p y) (row p z) i := by
    have one := B_count i;have ss := score i;have zz := extra i z B
    unfold rowQuota;omega
  by_cases le : row p y≤row p z
  · exact ⟨_,_,le,zcap,bound⟩
  · refine ⟨row p z,row p y,by omega,ycap,fun i => ?_⟩
    have h := bound i
    change (rowHoles p i H).card ≤ rowQuota R (row p z) (row p y) i
    unfold rowQuota at h ⊢
    omega


#print axioms allocate
end Erdos142CompositeFinite
