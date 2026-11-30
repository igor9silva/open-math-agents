import TodosOsReparosDaGrade

/-! Closed counts for the central choices. In the consecutive-prime
construction they give b^v (b+1)^(b-1-v), where v=g^2+2. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2700000

theorem grid_tiling {b q s r : ℕ} (hr : r<b) (hs : s<b) :
    grid b (q*b+s) r = (range (q+(if r<s then 1 else 0))).image (fun i => i*b+r) := by
  classical
  have hb : 0<b := by omega
  ext x
  constructor
  · intro hx
    obtain ⟨bound,res⟩:=mem_filter.mp hx
    have small:=mem_range.mp bound
    have restore:=Nat.mod_add_div x b
    rw [Nat.mul_comm b (x/b),res] at restore
    have cap : x/b≤q := by
      by_contra! fail
      have := Nat.mul_le_mul_right b (show q+1≤x/b by omega)
      rw [Nat.add_mul,Nat.one_mul] at this
      omega
    refine mem_image.mpr ⟨x/b,mem_range.mpr ?_,by omega⟩
    split_ifs with lt
    · omega
    · by_contra! eq
      have same : x/b=q := by omega
      rw [same] at restore
      omega
  · intro hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have ib:=mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,by simp [Nat.add_mod,Nat.mod_eq_of_lt hr]⟩
    by_cases less : i<q
    · have next:=Nat.mul_le_mul_right b (show i+1≤q by omega)
      rw [Nat.add_mul,Nat.one_mul] at next
      omega
    · split_ifs at ib with before
      · have : i=q := by omega
        subst i
        omega
      · omega

theorem grid_card {b q s r : ℕ} (hr : r<b) (hs : s<b) :
    (grid b (q*b+s) r).card=q+(if r<s then 1 else 0) := by
  have inj : Function.Injective (fun i : ℕ => i*b+r) := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<b) (Nat.add_right_cancel eq)
  rw [grid_tiling hr hs,card_image_of_injective _ inj,card_range]

theorem central_card {p b u v c : ℕ} (hc : c<b) (hv : v<b) (ht : u*b+v≤p*b) :
    (centralChoices p b (u*b+v) c).card=p-(u+(if c<v then 1 else 0)) := by
  have eq : centralChoices p b (u*b+v) c=grid b (p*b) c \ grid b (u*b+v) c := by
    ext x
    simp only [centralChoices,grid,mem_filter,mem_Ico,mem_sdiff,mem_range]
    omega
  have sub : grid b (u*b+v) c⊆grid b (p*b) c := by
    intro x hx
    obtain ⟨h,r⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le ht),r⟩
  have whole : (grid b (p*b) c).card=p := by
    simpa using grid_card (q:=p) hc (s:=0) (by omega)
  rw [eq,card_sdiff_of_subset sub,whole,grid_card hc hv]

theorem grid_count_closed {p b u v : ℕ} (hb : 0<b) (hv : v<b) (ht : u*b+v≤p*b) :
    (gridRepairs p b (u*b+v) (b-1)).card=
      (p-(u+1))^v*(p-u)^(b-1-v) := by
  have source : missingGrid b (b-1)=range (b-1) := by
    ext x;simp only [missingGrid,mem_erase,mem_range];omega
  rw [repairs_count,←Finset.prod_subtype (missingGrid b (b-1)) (by simp)
    (fun c => (centralChoices p b (u*b+v) c).card),source]
  have split : ∏ c∈range (b-1),(centralChoices p b (u*b+v) c).card =
      ∏ c∈range (b-1),(if c<v then p-(u+1) else p-u) := by
    apply prod_congr rfl
    intro c hc
    rw [central_card (by have := mem_range.mp hc;omega) hv ht]
    split_ifs <;> simp
  rw [split,←Finset.prod_filter_mul_prod_filter_not (range (b-1)) (fun c => c<v)]
  have first : (range (b-1)).filter (·<v)=range v := by ext x;simp;omega
  have second : (range (b-1)).filter (fun c => ¬c<v)=Ico v (b-1) := by ext x;simp;omega
  rw [first,second]
  have left : ∏ c∈range v,(if c<v then p-(u+1) else p-u)=(p-(u+1))^v := by
    calc
      _ = ∏ _c∈range v,(p-(u+1)) := prod_congr rfl (fun c h => if_pos (mem_range.mp h))
      _ = _ := by simp
  have right : ∏ c∈Ico v (b-1),(if c<v then p-(u+1) else p-u)=(p-u)^(b-1-v) := by
    calc
      _ = ∏ _c∈Ico v (b-1),(p-u) := prod_congr rfl (fun c h => if_neg (by have := (mem_Ico.mp h).1;omega))
      _ = _ := by simp
  rw [left,right]

theorem nearby_prime_count {b g : ℕ} (gap : 0<g) (small : g^2+2<b) :
    (gridRepairs (b+g) b ((g-1)*b+(g^2+2)) (b-1)).card=b^(g^2+2)*(b+1)^(b-1-(g^2+2)) := by
  have room : (g-1)*b+(g^2+2)≤(b+g)*b := by
    have h:=Nat.mul_le_mul_right b (show (g-1)+1≤b+g by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  rw [grid_count_closed (by omega) small room]
  congr 2 <;> omega

theorem thirteen_eleven : (gridRepairs 13 11 17 10).card=36735088896 := by
  exact nearby_prime_count (b:=11) (g:=2) (by decide) (by decide)

#print axioms nearby_prime_count
#print axioms thirteen_eleven
end Erdos142StepFringes
