import LimiarDeMaranNoPlato

/-! A gap of t unused sites allows a free (k+1)-term tail of length t
to be appended to any k-term-free core. A progression crossing the gap
takes at most one point from the tail. -/
namespace Erdos142Adjacent
open Finset Erdos142Seven
set_option maxHeartbeats 2200000

theorem length_mono {k : ℕ} (hk : 1 < k) (n : ℕ) : r k n ≤ r (k+1) n := by
  obtain ⟨A,fit,safe,size⟩:=ProgressionProduct.extremizer hk n
  have longer : (A:Set ℕ).IsAPOfLengthFree (k+1:ℕ) := by
    apply (free_iff (by omega) _).mpr
    intro a d hd path
    exact (free_iff hk _).mp safe a d hd (fun i hi => path i (by omega))
  change A.card=r k n at size
  rw [←size];exact ProgressionProduct.card_le_maxCard fit longer

theorem append_tail {k : ℕ} (hk : 1 < k) (N t : ℕ) :
    r k N+r (k+1) t ≤ r (k+1) (N+2*t) := by
  obtain ⟨A,fitA,safeA,na⟩:=ProgressionProduct.extremizer hk N
  obtain ⟨B,fitB,safeB,nb⟩:=ProgressionProduct.extremizer (k:=k+1) (by omega) t
  let shift:=N+t
  let T:=B.image (shift+·)
  have tail {x : ℕ} (hx : x∈T) : shift < x ∧ x ≤ shift+t := by
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    obtain ⟨yl,yu⟩:=mem_Icc.mp (fitB hy);omega
  have bound {x : ℕ} (hx : x∈A) : x ≤ N := (mem_Icc.mp (fitA hx)).2
  have dis : Disjoint A T := disjoint_left.mpr (fun x hx ht => by
    have a:=bound hx;have b:=tail ht;dsimp only [shift] at b;omega)
  have fit : A∪T⊆Icc 1 (N+2*t) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · have z:=mem_Icc.mp (fitA h);exact mem_Icc.mpr ⟨z.1,by omega⟩
    · have z:=tail h;dsimp only [shift] at z;exact mem_Icc.mpr ⟨by omega,by omega⟩
  have safe : ((A∪T : Finset ℕ):Set ℕ).IsAPOfLengthFree (k+1:ℕ) := by
    apply (free_iff (by omega) _).mpr
    intro a d hd path
    have mem (i : ℕ) (hi : i ≤ k) : a+i*d∈A∪T := path i (by omega)
    by_cases start_ : a∈T
    · obtain ⟨y,hy,hyx⟩:=mem_image.mp start_
      apply (free_iff (by omega : 1 < k+1) _).mp safeB y d hd
      intro i hi
      have am:=mem i (by omega)
      have z:=tail start_
      rcases mem_union.mp am with left|right
      · have bad:=bound left;dsimp only [shift] at z;omega
      · obtain ⟨v,hv,ev⟩:=mem_image.mp right
        exact (show v=y+i*d by omega) ▸ hv
    have first : a∈A := (mem_union.mp (by simpa using mem 0 (by omega))).resolve_right start_
    apply (free_iff hk _).mp safeA a d hd
    intro i hi
    by_contra outside
    have right:= (mem_union.mp (mem i (by omega))).resolve_left outside
    have reach:=tail right
    have end_:=mem k le_rfl
    have now := Nat.mul_le_mul_right d (show i+1 ≤ k by omega)
    rw [Nat.succ_mul] at now
    have far : t < d := by
      let P (v : ℕ):= a+v*d∈T
      have exists_ : ∃ v,P v := ⟨i,right⟩
      let s:=Nat.find exists_
      have hs : a+s*d∈T := Nat.find_spec exists_
      have si : s ≤ i := Nat.find_min' exists_ right
      have pos : 0 < s := by by_contra! zero;exact start_ (by simpa [show s=0 by omega] using hs)
      have prev : ¬P (s-1) := Nat.find_min exists_ (by change s-1 < s;omega)
      have left := (mem_union.mp (mem (s-1) (by omega))).resolve_right prev
      have lb:=bound left;have ub:=tail hs
      have eq:=congrArg (·*d) (Nat.sub_add_cancel (show 1 ≤ s by omega))
      simp only [Nat.add_mul,Nat.one_mul] at eq
      dsimp only [shift] at ub;omega
    rcases mem_union.mp end_ with left|right
    · have impossible:=bound left;dsimp only [shift] at reach;omega
    · have final_:=tail right;omega
  have cardT : T.card=B.card := card_image_of_injective _ (add_right_injective _)
  have counted:=ProgressionProduct.card_le_maxCard fit safe
  rwa [card_union_of_disjoint dis,cardT,na,nb] at counted

#print axioms append_tail
end Erdos142Adjacent
