import LinhasDeUmaUnicaAusencia
import AusenciasPorLinha

/-! In every d-row subwindow of a genuine singleton trace, its d hole
sites occupy distinct residues, also when the row indices are not adjacent. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2200000

theorem run_residue_image {p N u L a d : ℕ} {H : Finset ℕ} {col : ℕ → ℕ} (pp : 0 < p)
    (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (dp : 0 < d) (short : a+d ≤ L) :
    (range d).image (fun t => ((u+(a+t))*p+col (a+t))%d)=range d := by
  let W := window p (u+a) d H
  let site (t : ℕ) := (u+(a+t))*p+col (a+t)
  have eq : W=(range d).image site := by
    ext y;constructor
    · intro m
      have pos : 1 ≤ y := by have x := (mem_Icc.mp (mem_inter.mp m).2).1;omega
      obtain ⟨hy,lo,up⟩ := (window_iff pp pos).mp m
      let t := row p y-(u+a)
      have ri : row p y = u+(a+t) := by dsimp [t];omega
      have loc := (row_iff pp pos).mp ri
      have one : y∈rowHoles p (u+(a+t)) H := mem_inter.mpr ⟨hy,mem_Icc.mpr loc⟩
      have td : t < d := by dsimp [t];omega
      rw [run.unique (a+t) (by omega)] at one
      exact mem_image.mpr ⟨t,mem_range.mpr td,(mem_singleton.mp one).symm⟩
    · intro m;obtain ⟨t,in_,rfl⟩ := mem_image.mp m
      have td := mem_range.mp in_
      have pos : 1 ≤ site t := by have h := (run.columns (a+t) (by omega)).1;dsimp [site];omega
      apply (window_iff pp pos).mpr
      change _ ∧ _ ≤ row p ((u+(a+t))*p+col (a+t)) ∧ row p ((u+(a+t))*p+col (a+t)) < _
      rw [run_row pp run (by omega)]
      exact ⟨run_site run (by omega),by omega,by omega⟩
  have end_ := (Nat.mul_le_mul_right p (show u+a+d ≤ u+L by omega)).trans fits
  have limit : (u+a)*p+p*d=(u+a+d)*p := by ring
  have image_ := full_residues pp dp (start:=(u+a)*p) (by rwa [limit]) hit
  rw [limit] at image_
  change W.image (·%d)=range d at image_
  rw [eq,image_image] at image_;exact image_

theorem run_noncollision {p N u L i v d : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (iv : i < v) (vl : v < L) (apart : v-i < d) (dl : d ≤ L) :
    (i*p+col i)%d ≠ (v*p+col v)%d := by
  let a := min i (L-d)
  have al : a+d ≤ L := by dsimp [a];omega
  have ai : a ≤ i := min_le_left .. 
  have end_ : v < a+d := by dsimp [a];omega
  have full := run_residue_image pp fits hit run (a:=a) (by omega : 0 < d) al
  have inject := card_image_iff.mp (congrArg card full)
  intro same
  have x := inject (x₁:=i-a) (x₂:=v-a) (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by
    dsimp only
    rw [show a+(i-a)=i by omega,show a+(v-a)=v by omega]
    have bigger := (show i*p+col i ≡ v*p+col v [MOD d] from same).add_left (u*p)
    convert bigger using 1 <;> dsimp [Nat.ModEq] <;> ring_nf)
  omega

#print axioms run_noncollision
end Erdos142PrimeRigidity
