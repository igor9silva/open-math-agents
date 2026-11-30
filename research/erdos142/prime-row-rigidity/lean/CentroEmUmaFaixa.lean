import DuasGuardasNaFaixa
import DistanciasEmFaixas

namespace Erdos142ManyCenters
open Finset
set_option maxHeartbeats 2400000

def band (left s : ℕ) := Icc (left+4*s+1) (left+8*s)

structure LocalSites (p k j c left s : ℕ) where
  site : ℕ → ℕ
  fit : ∀ b,left < b → b ≤ left+8*s →
    1 ≤ site b ∧ site b ≤ top p k j ∧ site b%p=b
  block : ∀ a d i,1 ≤ a → 0 < d → d < p → i < k →
    a+(k-1)*d ≤ top p k j → a+i*d=c*p →
    ∃ t,t < k ∧ ∃ b,left < b ∧ b ≤ left+8*s ∧ a+t*d=site b

theorem local_exists {p k j c left s D : ℕ} (pk : p ≤ k) (jp : j < p)
    (cp : p-1-s < c) (ck : c ≤ k-1) (wide : D.factorial ≤ s) (cols : left+8*s ≤ j)
    (reach : top p k j ≤ c*p+s*(D+1))
    (dist : ℕ → ℕ)
    (fits : ∀ b∈band left s,dist b ≤ (p-1-s)*(p-1) ∧ (b:ZMod p) = -(dist b:ZMod p))
    (all : ∀ d,2 ≤ d → d < p → ∃ b∈band left s,∃ l,l ≤ p-1-s ∧ dist b=l*d)
    (D1 : 1 ≤ D) : Nonempty (LocalSites p k j c left s) := by
  classical
  obtain ⟨b,g,bl,bg,gu,guards_⟩ := guards (p:=p) left wide
  have sp : 0 < s := (Nat.factorial_pos _).trans_le wide
  have gp : g < p := by omega
  have xp : p ≤ c*p := Nat.le_mul_of_pos_left _ (by omega)
  have xn : c*p ≤ (k-1)*p := Nat.mul_le_mul_right p ck
  let site (y : ℕ) := if y=b then c*p+b else if y=g then c*p-(p-g) else
      if y∈band left s then c*p-dist y else (k-1)*p+y
  have atB : site b=c*p+b := by simp [site]
  have atG : site g=c*p-(p-g) := by simp [site,show g≠b by omega]
  have atY {y : ℕ} (hy : y∈band left s) : site y=c*p-dist y := by
    have low := (mem_Icc.mp hy).1
    simp [site,hy,show y≠b by omega,show y≠g by omega]
  have goodDist {y : ℕ} (hy : y∈band left s) : dist y < c*p := by
    have lim := (fits y hy).1
    have cap := Nat.mul_lt_mul_of_pos_right cp (show 0 < p by omega)
    exact lim.trans_lt ((Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans_lt cap)
  refine ⟨⟨site,?_,?_⟩⟩
  · intro y yl yu
    have yp : y < p := by omega
    unfold top
    by_cases isb : y=b
    · subst y; rw [atB]; exact ⟨by omega,by omega,after_col _ (by omega)⟩
    by_cases isg : y=g
    · subst y; rw [atG]
      exact ⟨by omega,by omega,before_col gp (by omega) (by rw [Nat.cast_sub gp.le,ZMod.natCast_self]; ring)⟩
    by_cases hy : y∈band left s
    · rw [atY hy]
      have short := goodDist hy
      exact ⟨by omega,by omega,before_col yp short.le (fits y hy).2⟩
    · rw [show site y=(k-1)*p+y by simp [site,isb,isg,hy]]
      exact ⟨by omega,by omega,after_col _ yp⟩
  · intro a d i _ d1 dp ik last cross
    by_cases small : d ≤ D
    · obtain ⟨dv1,dv2⟩ := guards_ d d1 small
      obtain ⟨r,hr⟩ := dv1
      obtain ⟨l,hl⟩ := dv2
      have s1 : r*d=b := by simpa [mul_comm] using hr.symm
      have s2 : l*d=p-g := by simpa [mul_comm] using hl.symm
      have bound : (l+r)*d ≤ p := by rw [Nat.add_mul,s1,s2]; omega
      have lr := (Nat.le_mul_of_pos_right (l+r) d1).trans (bound.trans pk)
      obtain ⟨t,tk,e⟩ := either_side ik cross
        (show site g+l*d=c*p by rw [atG,s2]; omega)
        (show site b=c*p+r*d by rw [atB,s1]) lr
      rcases e with h|h
      · exact ⟨t,tk,g,by omega,by omega,h⟩
      · exact ⟨t,tk,b,bl,by omega,h⟩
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
      rw [atY hy,data]
      omega

#print axioms local_exists
end Erdos142ManyCenters
