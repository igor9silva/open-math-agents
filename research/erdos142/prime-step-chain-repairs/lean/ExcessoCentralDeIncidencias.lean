import ParesParaPassosPrimos

/-! Every residue missing in the physical middle forces a matched
end-pair in that exact residue. Central collisions therefore strengthen
the offset bound, including at offsets below the budget parameter. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2200000

def centralClasses (p d t : ℕ) (H : Finset ℕ) :=
  (midF (p*d) t H).image (fun x => x%d)

def pairClasses (p d : ℕ) (Z : Finset (ℕ×ℕ)) :=
  (Z.filter (supports p d)).image (fun z => z.1%d)

def tailAt (p j d : ℕ) := (p-1-d)*p+j

def centralExcess (p j d : ℕ) (H : Finset ℕ) :=
  (midF (p*d) (tailAt p j d) H).card-(centralClasses p d (tailAt p j d) H).card

theorem missing_classes_require_pairs {p d t T W : ℕ} (hp : 0<p) (hd : 0<d)
    (near : t≤p*d) (front : t≤T) (back : W≤p*d) (H : Finset ℕ)
    (hits : HitsStep p d (p*d+t) H) :
    range d \ centralClasses p d t H ⊆ pairClasses p d (leftF T H ×ˢ rightF W H) := by
  intro c hc
  obtain ⟨lc,absent⟩:=mem_sdiff.mp hc
  rcases (step_iff hp hd near H).mp hits c (mem_range.mp lc) with inside|both
  · obtain ⟨x,xh,rem,l,r⟩:=inside
    exact False.elim (absent (mem_image.mpr ⟨x,mem_filter.mpr ⟨xh,l,r⟩,rem⟩))
  · obtain ⟨x,xh,y,yh,l,r,_,a,b,ordered⟩:=both
    apply mem_image.mpr
    refine ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨xh,by omega⟩,
      mem_filter.mpr ⟨yh,by omega⟩⟩,?_⟩,a⟩
    exact ⟨by dsimp;omega,a.trans b.symm,ordered⟩

private theorem geometry {p j S d : ℕ} (sp : S<p) (dp : d<p) (close : p-S≤d) :
    p*d+tailAt p j d=p*(p-1)+j ∧ tailAt p j d≤(S-1)*p+j ∧ p*(p-S)≤p*d := by
  have sub : p-1=d+(p-1-d) := by omega
  refine ⟨?_,?_,Nat.mul_le_mul_left p close⟩
  · unfold tailAt
    conv_rhs => rw [sub,Nat.mul_add,Nat.mul_comm p (p-1-d)]
    omega
  · unfold tailAt
    exact Nat.add_le_add_right (Nat.mul_le_mul_right p (by omega)) j

theorem middle_deficit {p j S d : ℕ} (sp : S<p) (dp : d<p) (close : p-S≤d)
    (room : (S-1)*p+j≤p*(p-S)) (H : Finset ℕ) (step : HitsStep p d (p*(p-1)+j) H) :
    d-(centralClasses p d (tailAt p j d) H).card≤(pairClasses p d (outerPairs p j S H)).card := by
  obtain ⟨identity,first,second⟩:=geometry (j:=j) sp dp close
  have hd : 0<d := by omega
  have sub : centralClasses p d (tailAt p j d) H⊆range d := by
    intro c hc;obtain ⟨x,_,rfl⟩:=mem_image.mp hc;exact mem_range.mpr (Nat.mod_lt _ hd)
  have all_:=missing_classes_require_pairs (by omega : 0<p) hd (by omega) first second H
    (identity.symm ▸ step)
  simpa only [card_sdiff_of_subset sub,card_range,outerPairs] using card_le_card all_

theorem collision_and_offset {p j S d : ℕ} (off : 0<j) (sp : S<p) (dp : d<p)
    (close : p-S≤d) (room : (S-1)*p+j≤p*(p-S)) (H : Finset ℕ)
    (unit : HitsStep p 1 (p*(p-1)+j) H) (step : HitsStep p d (p*(p-1)+j) H)
    (budget : H.card≤p+j-2) :
    p-d+centralExcess p j d H≤j+(pairClasses p d (outerPairs p j S H)).card := by
  let b:=p-1-d
  let t:=tailAt p j d
  obtain ⟨identity,first,second⟩:=geometry (j:=j) sp dp close
  have eq : t=b*p+j := rfl
  change p*d+t=p*(p-1)+j at identity
  change t≤_ at first
  have near : t≤p*d := by omega
  have hp : 0<p := by omega
  have lower:=unit_blocks (a:=0) (b:=b) hp H unit (by rw [←identity];omega)
  have upper:=unit_blocks (a:=p*d) (b:=b) hp H unit (by rw [←identity];omega)
  have lsub : H.filter (fun x => 0≤x ∧ x<0+b*p)⊆leftF t H := by
    intro x hx;obtain ⟨h,_,l⟩:=mem_filter.mp hx;exact mem_filter.mpr ⟨h,by omega⟩
  have rsub : H.filter (fun x => p*d≤x ∧ x<p*d+b*p)⊆rightF (p*d) H := by
    intro x hx;obtain ⟨h,r,_⟩:=mem_filter.mp hx;exact mem_filter.mpr ⟨h,r⟩
  have l:=lower.trans (card_le_card lsub)
  have r:=upper.trans (card_le_card rsub)
  have part:=partition_card near H
  have defic:=middle_deficit sp dp close room H step
  change d-(centralClasses p d t H).card≤_ at defic
  have projected : (centralClasses p d t H).card≤(midF (p*d) t H).card := card_image_le
  change p-d+((midF (p*d) t H).card-(centralClasses p d t H).card)≤_
  have bval : p=d+b+1 := by dsimp [b];omega
  omega

theorem collective_middle_deficit {p j S k : ℕ} (sp : S<p) (room : (S-1)*p+j≤p*(p-S))
    (H D : Finset ℕ) (near : ∀ d∈D,p-S≤d ∧ d<p)
    (hits : ∀ d∈D,HitsStep p d (p*(p-1)+j) H)
    (overlap : ∀ z∈outerPairs p j S H,(activeDirections p D z).card≤k) :
    (∑ d∈D,(d-(centralClasses p d (tailAt p j d) H).card))≤
      k*(usedPairs p D (outerPairs p j S H)).card := by
  apply le_trans _ (sum_degree_bound p k D (outerPairs p j S H) overlap)
  apply sum_le_sum
  intro d hd
  exact (middle_deficit sp (near d hd).2 (near d hd).1 room H (hits d hd)).trans card_image_le

theorem prime_middle_deficit {p j S : ℕ} (sp : S<p) (room : (S-1)*p+j≤p*(p-S))
    (H D : Finset ℕ) (near : ∀ d∈D,p-S≤d ∧ d<p) (prime : ∀ d∈D,d.Prime ∧ p<2*d)
    (hits : ∀ d∈D,HitsStep p d (p*(p-1)+j) H) :
    (∑ d∈D,(d-(centralClasses p d (tailAt p j d) H).card))≤
      2*(usedPairs p D (outerPairs p j S H)).card :=
  collective_middle_deficit sp room H D near hits (fun z _ => prime_pair_overlap D prime z)

#print axioms collision_and_offset
#print axioms prime_middle_deficit
end Erdos142StepFringes
