import CustoPeloMinimoMultiplo
import LinhasDeUmaUnicaAusencia

/-! With two excess holes there are only three singleton intervals. The
middle one either aligns both long neighbours or itself bounds the distance
between the two outer intervals. Only one logarithmic loss is needed. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2400000

theorem padded_two_cuts {p R : ℕ} {H : Finset ℕ} (two : 2 ≤ R) (cap : (exceptions p H 0 R).card ≤ 2) :
    ∃ x y,x < y ∧ y < R ∧ ∀ i,i < R → i ≠ x → i ≠ y → (rowHoles p i H).card=1 := by
  let E := exceptions p H 0 R
  have sub : E ⊆ range R := fun i hi => mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2
  obtain ⟨V,into,fits,n⟩ := exists_subsuperset_card_eq sub cap (by simpa only [card_range] using two)
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp n
  rw [eq] at into fits
  have ar := mem_range.mp (fits (mem_insert_self a {b}))
  have br := mem_range.mp (fits (mem_insert_of_mem (mem_singleton_self b)))
  have singleton {i : ℕ} (ir : i < R) (na : i ≠ a) (nb : i ≠ b) : (rowHoles p i H).card=1 := by
    by_contra bad
    have m : i∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,ir⟩,bad⟩
    have pair := into m;simp [na,nb] at pair
  by_cases cmp : a < b
  · exact ⟨a,b,cmp,br,fun i => singleton (i:=i)⟩
  · exact ⟨b,a,by omega,ar,fun _ ir n1 n2 => singleton ir n2 n1⟩

theorem band_interval_fee {p N R T a m n v J b g : ℕ} {H : Finset ℕ}
    (bound : BandFee p N R T) (am : a ≤ m) (mn : m ≤ n) (nv : n ≤ v) (vR : v ≤ R)
    (hit : hits p N H) (budget : H.card ≤ R+J) (b1 : 1 ≤ b) (bp : b ≤ p) (g1 : 1 ≤ g) (gp : g ≤ p)
    (ne : b ≠ g) (left : ∀ i,a ≤ i → i < m → i*p+b∈H) (right : ∀ i,n ≤ i → i < v → i*p+g∈H) :
    min (m-a) (v-n) ≤ 4*((n-m)+J+3)+2*((n-m)+J+1)*T := by
  apply bound (u:=a) (A:=m-a) (e:=n-m) (B:=v-n) (by omega) hit budget b1 bp g1 gp ne
  · intro i im;exact left _ (by omega) (by omega)
  · intro i iv;exact right _ (by omega) (by omega)

theorem three_band_deficit {p N R t T : ℕ} {H : Finset ℕ} (prime : p.Prime) (Rp : R=p-1)
    (r2 : 2 ≤ R) (fits : R*p ≤ N) (hit : hits p N H) (budget : H.card ≤ R+2)
    (root : p ≤ t*t) (bound : BandFee p N R T) (longer : 24+8*T < 8*(t+4)) :
    let Q := 8*(t+4)
    ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c 0 R).card ≤ 5*Q+30+2*(Q+5)*T := by
  classical
  let Q := 8*(t+4)
  have pp := prime.two_le
  have space : p*(p-1) ≤ N := by simpa [Rp,Nat.mul_comm] using fits
  obtain ⟨x,y,xy,yr,one⟩ := padded_two_cuts r2 (exceptional_budget prime.pos fits hit budget)
  have pick {u v : ℕ} (uv : u ≤ v) (vR : v ≤ R) (single : ∀ i,u ≤ i → i < v → (rowHoles p i H).card=1) :
      ∃ c,1 ≤ c ∧ c ≤ p ∧ (missing p H c u v).card ≤ Q ∧
        (Q ≤ v-u → ∀ i,u ≤ i → i < v → i*p+c∈H) := by
    by_cases short : v-u < Q
    · exact ⟨1,le_rfl,by omega,(missing_length ..).trans short.le,fun h => (short.not_ge h).elim⟩
    · have f := (Nat.mul_le_mul_right p (show u+(v-u) ≤ R by omega)).trans fits
      obtain ⟨b,b1,bp,full⟩ := actual_long_column (j:=3) prime.pos f space hit (by omega) root
        (show 8*(t+3+1) ≤ v-u by dsimp [Q] at short;omega) (fun i hi => single _ (by omega) (by omega))
      have full' (i : ℕ) (ui : u ≤ i) (iv : i < v) : i*p+b∈H := by
        simpa only [Nat.add_sub_of_le ui] using full (i-u) (by omega)
      exact ⟨b,b1,bp,by rw [no_missing full',card_empty];omega,fun _ => full'⟩
  obtain ⟨b,b1,bp,bc,bfull⟩ := pick (u:=0) (v:=x) (by omega) (by omega) (fun i _ ix => one i (by omega) (by omega) (by omega))
  obtain ⟨g,g1,gp,gc,gfull⟩ := pick (u:=x+1) (v:=y) (by omega) (by omega) (fun i l h => one i (by omega) (by omega) (by omega))
  obtain ⟨f,f1,fp,fc,ffull⟩ := pick (u:=y+1) (v:=R) (by omega) le_rfl (fun i l h => one i h (by omega) (by omega))
  have add (c : ℕ) : (missing p H c 0 R).card ≤ (missing p H c 0 x).card+(missing p H c (x+1) y).card+(missing p H c (y+1) R).card+2 := by
    have a := missing_split (p:=p) (u:=0) (m:=x) (v:=R) (c:=c) (H:=H)
    have b' := missing_split (p:=p) (u:=x+1) (m:=y) (v:=R) (c:=c) (H:=H)
    omega
  have adjacent {a m v b g : ℕ} (am : a ≤ m) (mv : m+1 ≤ v) (vR : v ≤ R)
      (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p)
      (lenA : Q ≤ m-a) (lenB : Q ≤ v-(m+1)) (left : ∀ i,a ≤ i → i < m → i*p+b∈H)
      (right : ∀ i,m+1 ≤ i → i < v → i*p+g∈H) : b=g := by
    by_contra ne
    have z := band_interval_fee bound am (Nat.le_succ m) mv vR hit budget bl bp gl gp ne left right
    rw [show m.succ-m=1 by omega] at z
    change min _ _ ≤ 24+8*T at z
    change 24+8*T < Q at longer;omega
  change ∃ c,1 ≤ c ∧ c ≤ p ∧ _ ≤ 5*Q+30+2*(Q+5)*T
  by_cases center : Q ≤ y-(x+1)
  · have leftCap : (missing p H g 0 x).card ≤ Q := by
      by_cases long : Q ≤ x-0
      · rw [←adjacent (a:=0) (by omega) (by omega) (by omega) b1 bp g1 gp long center (bfull long) (gfull center)];exact bc
      · have := missing_length p g 0 x H;omega
    have rightCap : (missing p H g (y+1) R).card ≤ Q := by
      by_cases long : Q ≤ R-(y+1)
      · rw [adjacent (by omega) (by omega) le_rfl g1 gp f1 fp center long (gfull center) (ffull long)];exact fc
      · exact (missing_length ..).trans (by omega)
    exact ⟨g,g1,gp,by have := add g;omega⟩
  · have mid (c : ℕ) : (missing p H c (x+1) y).card ≤ Q := (missing_length ..).trans (by omega)
    by_cases short : x-0 < Q
    · exact ⟨f,f1,fp,by have := add f;have := mid f;have := missing_length p f 0 x H;omega⟩
    by_cases small : R-(y+1) < Q
    · exact ⟨b,b1,bp,by have := add b;have := mid b;have := missing_length p b (y+1) R H;omega⟩
    by_cases same : b=f
    · subst f;exact ⟨b,b1,bp,by have := add b;have := mid b;omega⟩
    have z := band_interval_fee bound (show 0 ≤ x by omega) (show x ≤ y+1 by omega) (show y+1 ≤ R by omega) le_rfl hit budget b1 bp f1 fp same (bfull (by omega)) (ffull (by omega))
    have eQ : y+1-x ≤ Q+2 := by omega
    have mult := Nat.mul_le_mul_right T (show 2*((y+1-x)+2+1) ≤ 2*(Q+5) by omega)
    have smallSide : min x (R-(y+1)) ≤ 4*(Q+7)+2*(Q+5)*T := by simp only [Nat.sub_zero] at z;omega
    by_cases leftShort : x ≤ R-(y+1)
    · rw [min_eq_left leftShort] at smallSide
      have clean := no_missing (ffull (by omega))
      exact ⟨f,f1,fp,by have a := add f;rw [clean,card_empty] at a;have := mid f;have := missing_length p f 0 x H;omega⟩
    · rw [min_eq_right (by omega)] at smallSide
      have clean := no_missing (bfull (by omega))
      exact ⟨b,b1,bp,by have a := add b;rw [clean,card_empty] at a;have := mid b;have := missing_length p b (y+1) R H;omega⟩

#print axioms three_band_deficit
end Erdos142PrimeRigidity
