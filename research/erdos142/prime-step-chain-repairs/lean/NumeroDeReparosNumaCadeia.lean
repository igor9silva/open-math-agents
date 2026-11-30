import ContaSequenciasDeReparo
import TodosOsReparosMinimos

/-! Count the actual optimal hitting sets on a consecutive nonempty run. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 1500000

theorem blocks_range {m : ℕ} (hm : 0 < m) : blocks (range m)=range (m+1) := by
  ext k
  simp only [blocks,mem_union,mem_range,mem_image]
  constructor
  · rintro (h|⟨j,hj,rfl⟩) <;> omega
  · intro hk
    by_cases small : k < m
    · exact Or.inl small
    · exact Or.inr ⟨k-1,by omega,by omega⟩

theorem ends_range {m : ℕ} (hm : 0 < m) : ends (range m)={m-1} := by
  ext k
  simp only [ends,mem_filter,mem_range,mem_singleton]
  omega

abbrev OptimalRun (p m : ℕ) :=
  { H : Finset ℕ // Repairs p (range m) H ∧ H.card=m+1 }

private def offsets {m t : ℕ} (f : Fin (m+1)→Fin t) (k : ℕ) : ℕ :=
  if h:k < m+1 then (f ⟨k,h⟩).val+1 else 1

private theorem bounded_offsets {p m : ℕ} (hm : 0 < m) (f : Fin (m+1)→Fin (p-1)) :
    inRange p (range m) (offsets f) := by
  intro k hk
  rw [blocks_range hm,mem_range] at hk
  rw [offsets,dif_pos hk]
  have := (f ⟨k,hk⟩).isLt
  omega

private theorem compatible_offsets {m t : ℕ} (f : Down (m+1) t) :
    compatible (range m) (offsets f.val) := by
  intro j hj
  have small:=mem_range.mp hj
  have a : j < m+1 := by omega
  have b : j+1 < m+1 := by omega
  simp only [offsets,dif_pos a,dif_pos b]
  exact Nat.add_le_add_right (f.property (show (⟨j,a⟩:Fin (m+1))≤⟨j+1,b⟩ by exact Nat.le_succ _)) 1

private def toRepair {p m : ℕ} (hm : 0 < m) (f : Down (m+1) (p-1)) : OptimalRun p m :=
  ⟨chosen p (range m) (offsets f.val),
    (chosen_iff (bounded_offsets hm f.val)).mpr (compatible_offsets f),
    by simpa only [card_range,ends_range hm,card_singleton] using card_chosen (bounded_offsets hm f.val)⟩

private theorem index_of_offset {p k u : ℕ} (small : u<p) : (k*p+u)/p=k := by
  apply Nat.div_eq_of_lt_le (by omega)
  rw [Nat.add_mul,Nat.one_mul];omega

theorem shared_offsets {p : ℕ} {J : Finset ℕ} {u v : ℕ→ℕ} (bu : inRange p J u) (bv : inRange p J v)
    (same : chosen p J u=chosen p J v) {k : ℕ} (hk : k∈blocks J) : u k=v k := by
  have member : k*p+u k∈chosen p J u := mem_image_of_mem _ hk
  rw [same] at member
  obtain ⟨j,hj,eq⟩:=mem_image.mp member
  have idx:=congrArg (fun y => y/p) eq
  change (j*p+v j)/p=(k*p+u k)/p at idx
  rw [index_of_offset (bv j hj).2,index_of_offset (bu k hk).2] at idx
  subst j
  omega

private theorem repair_bijective {p m : ℕ} (hp : 2≤p) (hm : 0 < m) :
    Function.Bijective (toRepair (p:=p) hm) := by
  constructor
  · intro f g same
    apply Subtype.ext
    funext i
    apply Fin.ext
    have inside : i.val∈blocks (range m) := by rw [blocks_range hm];exact mem_range.mpr i.isLt
    have eq:=shared_offsets (bounded_offsets hm f.val) (bounded_offsets hm g.val) (congrArg Subtype.val same) inside
    simpa only [offsets,dif_pos i.isLt,Nat.add_right_cancel_iff] using eq
  · rintro ⟨H,hits,hsize⟩
    have sz : H.card=(range m).card+(ends (range m)).card := by
      simpa only [card_range,ends_range hm,card_singleton] using hsize
    obtain ⟨u,bu,weak,form⟩:=(all_minimizers hp _ _).mp ⟨hits,sz⟩
    have valid (i : Fin (m+1)) : 0<u i.val ∧ u i.val<p := by
      apply bu
      rw [blocks_range hm,mem_range]
      exact i.isLt
    let f (i : Fin (m+1)) : Fin (p-1) := ⟨u i.val-1,by have := valid i;omega⟩
    have anti : Antitone f := by
      apply Fin.antitone_iff_succ_le.mpr
      intro j
      exact Nat.sub_le_sub_right (weak j.val (mem_range.mpr j.isLt)) 1
    refine ⟨⟨f,anti⟩,Subtype.ext ?_⟩
    change chosen p (range m) (offsets f)=H
    rw [form]
    apply Finset.image_congr
    intro k hk
    have lt : k < m+1 := mem_range.mp (blocks_range hm ▸ hk)
    have pos:0<u k := (bu k hk).1
    simp only [offsets,dif_pos lt,f]
    omega

/-- Exact number of distinct minimum sets for m consecutive interior centers. -/
theorem count_optimal_run {p m : ℕ} (hp : 2≤p) (hm : 0 < m) :
    Nat.card (OptimalRun p m)=(p+m-1).choose (m+1) := by
  rw [←Nat.card_congr (Equiv.ofBijective _ (repair_bijective hp hm)),count_down]
  congr 1
  omega

#print axioms count_optimal_run
end Erdos142ChainRepair
