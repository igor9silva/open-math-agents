import OpcoesDasFaixas
import PrimeiraPosicaoLivre

/-! Choose one hole in every full row and locate the two possible
remaining holes. Their row indices bound the size of every row domain. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 2600000

def rowQuota (R a b i : ℕ) :=
  (if i<R then 1 else 0)+(if a=i then 1 else 0)+(if b=i then 1 else 0)

theorem row_filter {p N : ℕ} {H : Finset ℕ} (pp : 0<p) (fit : H⊆Icc 1 N) (i : ℕ) :
    rowHoles p i H=H.filter (fun x => row p x=i) := by
  ext x;constructor
  · intro m
    have hx := (mem_inter.mp m).1
    obtain ⟨_,lo,hi⟩ := (window_iff pp (mem_Icc.mp (fit hx)).1).mp m
    exact mem_filter.mpr ⟨hx,by omega⟩
  · intro m
    obtain ⟨hx,eq⟩ := mem_filter.mp m
    exact (window_iff pp (mem_Icc.mp (fit hx)).1).mpr ⟨hx,by omega,by omega⟩

theorem row_within {p R x : ℕ} (pp : 3 ≤ p) (inside : x∈Icc 1 (R*p+3)) : row p x ≤ R := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp inside
  have bound := ((row_iff (i:=row p x) (by omega : 0<p) lo).mp rfl).1
  by_contra! large
  have q := Nat.mul_le_mul_right p large
  rw [Nat.succ_mul] at q;omega

theorem allocate_two {p : ℕ} {H : Finset ℕ} (pp : 3 ≤ p) (fit : H⊆Icc 1 ((p-1)*p+3))
    (hit : hits p ((p-1)*p+3) H) (count : H.card=p+1) :
    ∃ a b,a ≤ b ∧ b ≤ p-1 ∧ ∀ i,(rowHoles p i H).card ≤ rowQuota (p-1) a b i := by
  classical
  let R := p-1
  have nonempty (i : ℕ) (m : i∈range R) :=
    row_nonempty (by omega : 0<p) (Nat.le_add_right (R*p) 3) (mem_range.mp m) hit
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
  have two : (H \ B).card=2 := by dsimp only [R] at size;omega
  obtain ⟨y,z,yz,pair⟩ := card_eq_two.mp two
  have H_eq : H=insert y (insert z B) := by
    rw [←sdiff_union_of_subset sub,pair];simp
  have yh : y∈H := H_eq ▸ mem_insert_self .. 
  have zh : z∈H := H_eq ▸ mem_insert_of_mem (mem_insert_self ..)
  have ycap := row_within pp (fit yh)
  have zcap := row_within pp (fit zh)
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

theorem rowList_mem {p u w x : ℕ} : x∈rowList p u w ↔ u*p<x ∧ x≤u*p+w := by
  constructor
  · intro m;obtain ⟨i,ii,rfl⟩ := List.mem_map.mp m;have := List.mem_range.mp ii;omega
  · rintro ⟨l,h⟩;exact List.mem_map.mpr ⟨x-(u*p+1),List.mem_range.mpr (by omega),by omega⟩

theorem several_option {p u w k : ℕ} {T : Finset ℕ} (fit : ∀ x∈T,u*p<x ∧ x≤u*p+w)
    (size : T.card≤k) (wk : k≤w) :
    ∃ z∈severalDomain p u w k,∀ x∈T,z.testBit x=true := by
  classical
  let ls := rowList p u w
  have nd : ls.Nodup := List.Nodup.map (fun a b e => by change u*p+1+a=u*p+1+b at e;omega) List.nodup_range
  have all_ : T⊆ls.toFinset := fun x hx => List.mem_toFinset.mpr (rowList_mem.mpr (fit x hx))
  have num : ls.toFinset.card=w := by rw [List.toFinset_card_of_nodup nd];simp [ls,rowList]
  obtain ⟨V,tv,vl,count⟩ := exists_subsuperset_card_eq all_ size (by omega : k ≤ ls.toFinset.card)
  let q := ls.filter (·∈V)
  have eq : q.toFinset=V := by
    ext x;simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,q]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (vl h),h⟩⟩
  have sublist : List.Sublist q ls := List.filter_sublist
  have len : q.length=k := by
    rw [←List.toFinset_card_of_nodup (nd.sublist sublist),eq,count]
  refine ⟨siteMask q,List.mem_map.mpr ⟨q,List.mem_sublistsLen.mpr ⟨sublist,len⟩,rfl⟩,?_⟩
  intro x hx;apply site_bit;apply List.mem_toFinset.mp;rw [eq];exact tv hx

#print axioms allocate_two
#print axioms several_option
end Erdos142DomainProof
