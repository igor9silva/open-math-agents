import CustoDeUmaColisaoLocal
import InverteAsLinhasMistas

/-! The two initial color ranges from the theorem of Landman, Robertson
and Culver. They complete the finite profile before the first divisor. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142MixedPlateau Erdos142Composite Erdos142Adjacent
set_option maxHeartbeats 2000000

theorem unit_below_least {k e : ℕ} (ep : 0 < e) (ed : e < k.minFac) : e.Coprime k := by
  by_contra bad
  obtain ⟨p,pr,pe,pk⟩:=Nat.Prime.not_coprime_iff_dvd.mp bad
  have lo:=Nat.minFac_le_of_dvd pr.two_le pk
  have hi:=Nat.le_of_dvd ep pe
  omega

theorem multiples_lower {k c n : ℕ} (k2 : 1 < k) (c1 : 1 ≤ c) (end_ : n < c*k)
    (units : ∀ e,0 < e → 1+(k-1)*e ≤ n → e.Coprime k) : n < w₂ k c := by
  let H:=(Icc 1 n).filter (fun x => k∣x)
  have fit : H⊆Icc 1 n := filter_subset ..
  have covers : H⊆(Icc 1 (c-1)).image (·*k) := by
    intro x hx
    obtain ⟨box,dvd⟩:=mem_filter.mp hx
    obtain ⟨i,eq⟩:=dvd
    obtain ⟨low,cap⟩:=mem_Icc.mp box
    rw [Nat.mul_comm k i] at eq
    have hi : i < c := Nat.lt_of_mul_lt_mul_right (eq ▸ cap.trans_lt end_)
    have nz : 0 < i := by by_contra! none;have := (show i=0 by omega);simp [this] at eq;omega
    exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨nz,by omega⟩,eq.symm⟩
  have few:=(card_le_card covers).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at few
  apply mixed_gt_of_hit k2 fit _ (by omega)
  rintro ⟨a,e⟩ ⟨a1,ep,last_⟩
  change 1 ≤ a at a1
  change 0 < e at ep
  change a+(k-1)*e ≤ n at last_
  let inst : NeZero k:=⟨by omega⟩
  let z:ZMod k:=(-(a:ZMod k))*(e:ZMod k)⁻¹
  have id_ : z*e+(a:ZMod k)=0 := by
    dsimp only [z];rw [mul_assoc,mul_comm (e:ZMod k)⁻¹,ZMod.coe_mul_inv_eq_one e (units e ep (by omega)),mul_one,neg_add_cancel]
  have same : (a+z.val*e)%k=0%k := (ZMod.natCast_eq_natCast_iff ..).mp (by
    push_cast;rw [ZMod.natCast_zmod_val];linear_combination id_)
  have iz:=z.val_lt
  have bound:=Nat.mul_le_mul_right e (show z.val ≤ k-1 by omega)
  refine ⟨z.val,iz,mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 1 ≤ a+z.val*e;omega,by change a+z.val*e ≤ n;omega⟩,?_⟩⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa [sites] using same)

theorem colors_before_factor {k c : ℕ} (k2 : 1 < k) (c1 : 1 ≤ c) (cd : c < k.minFac) :
    w₂ k c=c*k := by
  have ck : c < k := cd.trans_le (Nat.minFac_le (by omega))
  have cn:=Nat.le_mul_of_pos_right c (show 0 < k by omega)
  have lo:=multiples_lower (n:=c*k-1) k2 c1 (by omega) (by
    intro e ep fits
    apply unit_below_least ep
    by_contra! high
    have m:=Nat.mul_le_mul_left (k-1) (show c+1 ≤ e by omega)
    rw [Nat.mul_succ,Nat.mul_comm (k-1) c] at m
    have part:=congrArg (c*·) (Nat.sub_add_cancel (show 1 ≤ k by omega))
    rw [Nat.mul_add,Nat.mul_one] at part
    omega)
  have hi:=length_color_cap k2 c
  rw [Nat.mul_comm k c] at hi;omega

theorem first_divisor_upper {k c : ℕ} (k2 : 1 < k) (c2 : 2 ≤ c) (div : c∣k) :
    w₂ k c ≤ c*(k-1)+1 := by
  let n:=c*(k-1)+1
  have cn:=Nat.le_mul_of_pos_right c (show 0 < k-1 by omega)
  apply mixed_le_of_no_hit k2 (show c ≤ n by dsimp only [n];omega)
  intro H fit hit few
  obtain ⟨F,inc,box,sz⟩:=exists_subsuperset_card_eq fit (show H.card ≤ c-1 by omega)
    (by simpa using (show c-1 ≤ n by dsimp only [n];omega) : c-1 ≤ (Icc 1 n).card)
  have meets : hits k n F := by
    intro e ok;obtain ⟨i,ik,m⟩:=hit _ ok;exact ⟨i,ik,inc m⟩
  obtain ⟨y,h⟩:=ordered_exists c2 box sz
  have part:=congrArg (c*·) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm c k] at part
  have total:=deficit_eq h k2.le meets (i:=c) le_rfl
  rw [h.last_] at total;dsimp only [n] at total
  obtain ⟨i,_,m⟩:=meets (1,c) ⟨show 1 ≤ 1 by decide,show 0 < c by omega,
    by change 1+(k-1)*c ≤ n;dsimp only [n];rw [Nat.mul_comm];omega⟩
  obtain ⟨j,_,jc,eq⟩:=h.support.mp m
  change y j=1+i*c at eq
  have cost:=deficit_eq h k2.le meets jc.le
  rw [eq] at cost
  have mon:=deficit_mono h k2.le meets jc.le le_rfl
  have residue : c∣(deficit k y j+1) := by
    have yes:=dvd_mul_of_dvd_left div j
    rw [←cost,show deficit k y j+(1+i*c)=(deficit k y j+1)+i*c by omega] at yes
    exact (Nat.dvd_add_iff_left (dvd_mul_left c i)).mpr yes
  have large:=Nat.le_of_dvd (Nat.succ_pos _) residue
  omega

theorem colors_at_factor {k : ℕ} (k2 : 1 < k) :
    w₂ k k.minFac=k.minFac*(k-1)+1 := by
  let c:=k.minFac
  have c2 : 2 ≤ c := (Nat.minFac_prime (by omega)).two_le
  have pos:=Nat.le_mul_of_pos_right c (show 0 < k-1 by omega)
  have cut:=congrArg (c*·) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  rw [Nat.mul_add,Nat.mul_one] at cut
  have lower:=multiples_lower (c:=c) (n:=c*(k-1)) k2 (by omega) (by omega) (by
    intro e ep fits
    apply unit_below_least ep
    by_contra! high
    have m:=Nat.mul_le_mul_left (k-1) (show c ≤ e from high)
    rw [Nat.mul_comm (k-1) c] at m;omega)
  exact Nat.le_antisymm (first_divisor_upper k2 c2 (Nat.minFac_dvd k)) lower

#print axioms colors_before_factor
#print axioms colors_at_factor
end Erdos142OrderedSites
