import CentroEmUmaFaixa

/-! Give each small step its own pair of columns. A band of length
3 D² suffices for all steps up to D, regardless of the starting column.
This avoids a factorial or lcm restriction on the number of centers. -/
namespace Erdos142ManyCenters
open Finset
set_option maxHeartbeats 2200000

def guardBase (left D d : ℕ) := left+3*D*(d-1)
def rightGuard (left D d : ℕ) := (guardBase left D d/d+1)*d
def leftGuard (left D p d : ℕ) := rightGuard left D d+d+p%d

theorem small_pair {left D p d : ℕ} (d1 : 0 < d) (dm : d ≤ D) :
    guardBase left D d < rightGuard left D d ∧ rightGuard left D d < leftGuard left D p d ∧
    leftGuard left D p d ≤ guardBase left D d+3*D ∧
    d∣rightGuard left D d ∧ d∣p-leftGuard left D p d := by
  let u:=guardBase left D d
  have part:=Nat.mod_add_div u d
  rw [mul_comm d] at part
  have rem:=Nat.mod_lt u d1
  have high:=Nat.mod_lt p d1
  have b : rightGuard left D d=(u/d)*d+d := by unfold rightGuard;rw [Nat.succ_mul]
  have bound : u < rightGuard left D d ∧ rightGuard left D d ≤ u+d := by omega
  have div : d∣rightGuard left D d := dvd_mul_left d _
  have eq : leftGuard left D p d % d=p%d := by simp [leftGuard,rightGuard,Nat.add_mod]
  exact ⟨bound.1,by unfold leftGuard;omega,by unfold leftGuard;change _ ≤ u+3*D;omega,
    div,Nat.ModEq.dvd' eq⟩

theorem guards_local_sites {p k j c left s D : ℕ} (pk : p ≤ k) (jp : j < p)
    (cp : p-1-s < c) (ck : c ≤ k-1) (wide : D^2 ≤ s) (cols : left+8*s ≤ j)
    (reach : top p k j ≤ c*p+s*(D+1)) (dist : ℕ → ℕ)
    (fits : ∀ b∈band left s,dist b ≤ (p-1-s)*(p-1) ∧ (b:ZMod p) = -(dist b:ZMod p))
    (all : ∀ d,2 ≤ d → d < p → ∃ b∈band left s,∃ l,l ≤ p-1-s ∧ dist b=l*d)
    (D1 : 1 ≤ D) : Nonempty (LocalSites p k j c left s) := by
  classical
  let G:=Icc 1 D
  let b:=rightGuard left D
  let g:=leftGuard left D p
  have pair {d : ℕ} (hd : d∈G) : guardBase left D d < b d ∧ b d < g d ∧
      g d ≤ guardBase left D d+3*D ∧ d∣b d ∧ d∣p-g d :=
    small_pair (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have slots {d e : ℕ} (de : d < e) (dp : 0 < d) : guardBase left D d+3*D ≤ guardBase left D e := by
    have cmp:=Nat.mul_le_mul_left (3*D) (show d ≤ e-1 by omega)
    have si:=congrArg (3*D*·) (Nat.sub_add_cancel (show 1 ≤ d by omega))
    rw [Nat.mul_add,Nat.mul_one] at si
    unfold guardBase;omega
  have before {d : ℕ} (hd : d∈G) : g d ≤ left+3*s := by
    obtain ⟨dp,dm⟩:=mem_Icc.mp hd
    have room:=Nat.mul_le_mul_left (3*D) dm
    have si:=congrArg (3*D*·) (Nat.sub_add_cancel dp)
    rw [Nat.mul_add,Nat.mul_one] at si
    have top_:= (pair hd).2.2.1
    unfold guardBase at top_; nlinarith only [top_,si,room,wide]
  have low {d : ℕ} (hd : d∈G) : left < b d := (Nat.le_add_right ..).trans_lt (pair hd).1
  have apart {d e : ℕ} (hd : d∈G) (he : e∈G) : g d ≠ b e := by
    rcases lt_trichotomy d e with lt|eq|gt
    · exact ((pair hd).2.2.1.trans ((slots lt (mem_Icc.mp hd).1))).trans_lt (pair he).1 |>.ne
    · subst e;exact (pair hd).2.1.ne'
    · have ge:=((pair he).2.2.1.trans (slots gt (mem_Icc.mp he).1)).trans_lt (pair hd).1
      exact ((pair he).2.1.trans (ge.trans (pair hd).2.1)).ne'
  let B:=G.image b
  let A:=G.image g
  let site (y : ℕ) := if y∈B then c*p+y else if y∈A then c*p-(p-y) else
      if y∈band left s then c*p-dist y else (k-1)*p+y
  have atB {d : ℕ} (hd : d∈G) : site (b d)=c*p+b d := if_pos (mem_image_of_mem _ hd)
  have atG {d : ℕ} (hd : d∈G) : site (g d)=c*p-(p-g d) := by
    have out : g d∉B := by rintro h; obtain ⟨e,he,eq⟩:=mem_image.mp h; exact apart hd he eq.symm
    have inside : g d∈A := mem_image_of_mem g hd
    simp only [site,if_neg out,if_pos inside]
  have atY {y : ℕ} (hy : y∈band left s) : site y=c*p-dist y := by
    have start_:=(mem_Icc.mp hy).1
    have offB : y∉B := by rintro h;obtain ⟨d,hd,rfl⟩:=mem_image.mp h;have := before hd;have := (pair hd).2.1;omega
    have offA : y∉A := by rintro h;obtain ⟨d,hd,rfl⟩:=mem_image.mp h;have := before hd;omega
    simp only [site,if_neg offB,if_neg offA,if_pos hy]
  have xp : p ≤ c*p := Nat.le_mul_of_pos_left _ (by omega)
  have xn : c*p ≤ (k-1)*p := Nat.mul_le_mul_right p ck
  have goodDist {y : ℕ} (hy : y∈band left s) : dist y < c*p := by
    have z:=Nat.mul_lt_mul_of_pos_right cp (show 0 < p by omega)
    exact (fits y hy).1.trans_lt ((Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans_lt z)
  refine ⟨⟨site,?_,?_⟩⟩
  · intro y yl yu
    have yp : y < p := by omega
    unfold top
    by_cases rb : y∈B
    · rw [show site y=c*p+y by simp [site,rb]]
      exact ⟨by omega,by omega,after_col _ yp⟩
    by_cases lg : y∈A
    · rw [show site y=c*p-(p-y) by simp [site,rb,lg]]
      exact ⟨by omega,by omega,before_col yp (by omega) (by rw [Nat.cast_sub yp.le,ZMod.natCast_self];ring)⟩
    by_cases hy : y∈band left s
    · rw [atY hy];have z:=goodDist hy
      exact ⟨by omega,by omega,before_col yp z.le (fits y hy).2⟩
    · rw [show site y=(k-1)*p+y by simp [site,rb,lg,hy]]
      exact ⟨by omega,by omega,after_col _ yp⟩
  · intro a d i _ d1 dp ik last cross
    by_cases small : d ≤ D
    · have hd : d∈G := mem_Icc.mpr ⟨d1,small⟩
      obtain ⟨_,bg,_,⟨r,hr⟩,⟨l,hl⟩⟩:=pair hd
      have bl:=low hd
      have gu:=before hd
      have s1 : r*d=b d := by simpa [mul_comm] using hr.symm
      have s2 : l*d=p-g d := by simpa [mul_comm] using hl.symm
      have bound : (l+r)*d ≤ p := by rw [Nat.add_mul,s1,s2];omega
      have lr := (Nat.le_mul_of_pos_right (l+r) d1).trans (bound.trans pk)
      obtain ⟨t,tk,e⟩:=either_side ik cross
        (show site (g d)+l*d=c*p by rw [atG hd,s2];omega)
        (show site (b d)=c*p+r*d by rw [atB hd,s1]) lr
      exact e.elim (fun h => ⟨t,tk,g d,by omega,by omega,h⟩)
        (fun h => ⟨t,tk,b d,bl,by omega,h⟩)
    · obtain ⟨y,hy,l,tail,data⟩ := all d (by omega) dp
      have split := congrArg (·*d) (Nat.sub_add_cancel (show i ≤ k-1 by omega))
      simp only [Nat.add_mul] at split
      have cmp := Nat.mul_le_mul_left s (show D+1 ≤ d by omega)
      have space : (k-1-i)*d ≤ s*d := by omega
      have back : k-1-i ≤ s := Nat.le_of_mul_le_mul_right space d1
      have li : l ≤ i := by omega
      have adv := congrArg (·*d) (Nat.sub_add_cancel li)
      simp only [Nat.add_mul] at adv
      obtain ⟨yl,yu⟩ := mem_Icc.mp hy
      refine ⟨i-l,by omega,y,by omega,yu,?_⟩
      rw [atY hy,data]; omega

#print axioms guards_local_sites
end Erdos142ManyCenters
