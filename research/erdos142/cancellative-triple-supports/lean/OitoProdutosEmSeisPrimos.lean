import TabelaDasTriplasQueCancelam

/-! A multiplicatively separated family of three-factor products in a
common interval is cancellative. On six labels it has at most eight members.
The extremal bound for cancellative triple systems is due to Bollobás (1974). -/
namespace Erdos142TripleSupports
open Finset Erdos142ParallelSets Erdos142BitSliced
set_option maxRecDepth 80000
set_option maxHeartbeats 2200000

theorem no_nine {F : Finset ℕ} (within : F⊆range 20)
    (veto : ∀ w∈clashes,¬(w.a∈F ∧ w.b∈F ∧ w.c∈F)) : F.card≤8 := by
  by_contra! big
  let v (i : ℕ) := decide (i∈insert 20 F)
  obtain ⟨p,hp,j,hj,row⟩:=realizes_mixed 16 5 v
  have column_ok (i : ℕ) (h : i<20) : (mixedCol 16 5 p i).testBit j=decide (i∈F) := by
    rw [row _ (by omega)]
    simp [v,show i≠20 by omega]
  have count_real : ((List.range 20).filter v).length=F.card := by
    have eq : ((List.range 20).filter v).toFinset=F := by
      ext x
      simp only [List.mem_toFinset,List.mem_filter,List.mem_range,v,decide_eq_true_eq,mem_insert]
      exact ⟨fun ⟨h,d⟩ => d.resolve_left (by omega),fun h => ⟨mem_range.mp (within h),Or.inr h⟩⟩
    rw [←List.toFinset_card_of_nodup (List.nodup_range.filter v),eq]
  have counted : (countTree.sites.filter v).length=F.card+7 := by
    rw [indices,List.filter_append,List.length_append,count_real]
    simp [v]
  have all := detected (k:=16) (b:=5) (p:=p) (guard:=4) (clashes.map Clash.edge) countTree v hj
  have seen : ∀ i∈countTree.sites,(mixedCol 16 5 p i).testBit j=v i := by
    intro i hi;apply row
    rw [indices,List.mem_append] at hi
    rcases hi with h|h
    · have := List.mem_range.mp h;omega
    · have eq : i=20 := by simpa using h
      omega
  have absent : ∀ e∈clashes.map Clash.edge,e.selected (fun i => (mixedCol 16 5 p i).testBit j)=false := by
    intro e he
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp he
    obtain ⟨ha,hb,hc,_⟩:=valid_rows w hw
    simp only [Clash.edge,Edge.selected,column_ok w.a ha,column_ok w.b hb,column_ok w.c hc]
    by_cases a : w.a∈F <;> by_cases b : w.b∈F <;> by_cases c : w.c∈F <;> simp_all
  have upper := card_le_card within
  simp only [card_range] at upper
  have impossible:=all seen absent (by rw [counted];omega) (by rw [counted];omega)
  change (emptyPage p).testBit j=true at impossible
  rw [pages ⟨p,hp⟩] at impossible
  simp at impossible

def weight (f : Site→ℕ) (i : ℕ) := ∏ x∈sites i, f x

private theorem swap_impossible {U L m a b : ℕ} (positive : 0 < a)
    (lower : L ≤ m * a) (upper : m * b < U) (spread : U * a ≤ L * b) : False := by
  have h1:=Nat.mul_le_mul_right b lower
  have h2:=Nat.mul_lt_mul_of_pos_right upper positive
  have eq : m * a * b = m * b * a := by ring
  omega

theorem at_most_eight_products (f : Site→ℕ) (positive : ∀ x,0<f x)
    (F : Finset ℕ) (within : F⊆range 20) (L U : ℕ)
    (band : ∀ i∈F,L≤weight f i ∧ weight f i<U)
    (separated : ∀ i∈F,∀ x∈sites i,∀ y∈sites i,x≠y →
      U*f x≤L*f y ∨ U*f y≤L*f x) : F.card≤8 := by
  apply no_nine within
  intro w hw h
  obtain ⟨ha,hb,hc⟩:=h
  obtain ⟨_,_,_,neq,xa,yb,xc,yc,same⟩:=valid_rows w hw
  let m := ∏ z∈(sites w.a).erase w.x,f z
  have first : m*f w.x=weight f w.a := prod_erase_mul _ _ xa
  have second : m*f w.y=weight f w.b := by
    dsimp [m];rw [same];exact prod_erase_mul _ _ yb
  obtain ⟨la,ua⟩:=band w.a ha
  obtain ⟨lb,ub⟩:=band w.b hb
  rw [←first] at la ua
  rw [←second] at lb ub
  rcases separated w.c hc w.x xc w.y yc neq with xy|yx
  · exact swap_impossible (positive _) la ub xy
  · exact swap_impossible (positive _) lb ua yx

#print axioms no_nine
#print axioms at_most_eight_products
end Erdos142TripleSupports
