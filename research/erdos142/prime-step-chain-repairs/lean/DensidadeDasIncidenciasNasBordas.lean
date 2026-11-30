import IncidenciasEntreAsBordas

/-! Bounds on the number of selected pairs and on incidence in the full
ambient rectangle. Together with collective_incidence these compare the
average number of supported steps for the selected and ambient pairs. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2300000

private theorem split_at (H : Finset ℕ) (w : ℕ) :
    (leftF w H).card+(rightF w H).card=H.card := by
  simpa only [leftF,rightF,not_lt] using H.card_filter_add_card_filter_not (·<w)

theorem fringe_sizes {p j S : ℕ} (off : 0<j) (js : j≤S) (sp : S<p)
    (H : Finset ℕ) (unit : HitsStep p 1 (p*(p-1)+j) H) (budget : H.card≤p+j-2) :
    (leftF ((S-1)*p+j) H).card≤S+j-2 ∧ (rightF (p*(p-S)) H).card≤S+j-2 := by
  let t:=(S-1)*p+j
  let w:=p*(p-S)
  have end_ : w+t=p*(p-1)+j := by
    dsimp [w,t]
    rw [show p-1=(p-S)+(S-1) by omega,Nat.mul_add,Nat.mul_comm p (S-1)]
    omega
  have rev : (p-S)*p=w := Nat.mul_comm _ _
  have left:=unit_blocks (a:=0) (b:=p-S) (by omega : 0<p) H unit (by rw [rev,zero_add,←end_];omega)
  have right:=unit_blocks (a:=t) (b:=p-S) (by omega : 0<p) H unit (by rw [rev,add_comm,end_])
  have lsub : H.filter (fun x => 0≤x ∧ x<0+(p-S)*p)⊆leftF w H := by
    intro x hx;obtain ⟨h,_,v⟩:=mem_filter.mp hx;exact mem_filter.mpr ⟨h,by omega⟩
  have rsub : H.filter (fun x => t≤x ∧ x<t+(p-S)*p)⊆rightF t H := by
    intro x hx;obtain ⟨h,v,_⟩:=mem_filter.mp hx;exact mem_filter.mpr ⟨h,v⟩
  have a:=left.trans (card_le_card lsub)
  have b:=right.trans (card_le_card rsub)
  have c:=split_at H w
  have e:=split_at H t
  change (leftF t H).card≤S+j-2 ∧ (rightF w H).card≤S+j-2
  omega

theorem number_of_outer_pairs {p j S : ℕ} (off : 0<j) (js : j≤S) (sp : S<p)
    (H : Finset ℕ) (unit : HitsStep p 1 (p*(p-1)+j) H) (budget : H.card≤p+j-2) :
    (outerPairs p j S H).card≤(S+j-2)^2 := by
  obtain ⟨l,r⟩:=fringe_sizes off js sp H unit budget
  simpa only [outerPairs,card_product,pow_two] using Nat.mul_le_mul l r

def ambientPairs (w t : ℕ) := range t ×ˢ Ico w (w+t)

theorem ambient_one_step (p w t d : ℕ) :
    ((ambientPairs w t).filter (supports p d)).card ≤ t*(t/d+1) := by
  classical
  let f (z : ℕ×ℕ) := (z.1,(z.2-w)/d)
  have inj : ((ambientPairs w t).filter (supports p d)).card ≤
      (range t ×ˢ range (t/d+1)).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨rect,_⟩:=mem_filter.mp hz
      obtain ⟨x,y⟩:=mem_product.mp rect
      obtain ⟨yl,yr⟩:=mem_Ico.mp y
      have hd : (z.2-w)/d≤t/d := Nat.div_le_div_right (by omega)
      exact mem_product.mpr ⟨x,mem_range.mpr (by dsimp [f];omega)⟩
    · rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab equal
      obtain ⟨ma,_,m1,_⟩:=mem_filter.mp hxy
      obtain ⟨mb,_,m2,_⟩:=mem_filter.mp hab
      obtain ⟨eqx,eqdiv⟩:=Prod.mk.inj equal
      dsimp [f] at eqx eqdiv
      subst a
      have ly : w≤y := (mem_Ico.mp (mem_product.mp ma).2).1
      have lb : w≤b := (mem_Ico.mp (mem_product.mp mb).2).1
      have eqmod : Nat.ModEq d y b := m1.symm.trans m2
      have common : (y-w)%d=(b-w)%d :=
        Nat.ModEq.sub ly lb eqmod (Nat.ModEq.refl w)
      have first:=Nat.mod_add_div (y-w) d
      rw [common,eqdiv] at first
      have last:=Nat.mod_add_div (b-w) d
      have same : y=b := by omega
      subst b;rfl
  simpa using inj

theorem ambient_incidence (p j S w t : ℕ) (sp : S<p) :
    (∑ z∈ambientPairs w t,multiplicity p j S z) ≤ (S-j)*(t*(t/(p-S)+1)) := by
  rw [swap_counts]
  calc
    _ ≤ ∑ _i∈range (S-j),t*(t/(p-S)+1) := by
      apply sum_le_sum
      intro i hi
      have hit:=mem_range.mp hi
      have denom : p-S≤p-(j+1+i) := by omega
      have h:=Nat.div_le_div_left (a:=t) denom (by omega)
      exact (ambient_one_step p w t _).trans (Nat.mul_le_mul_left t (by omega))
    _ = _ := by simp

#print axioms number_of_outer_pairs
#print axioms ambient_incidence
end Erdos142StepFringes
