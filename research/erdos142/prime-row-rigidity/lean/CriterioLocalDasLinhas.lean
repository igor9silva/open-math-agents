import ResiduosDoTraco

/-! An exact local hitting test for an interval of L full singleton rows.
For each step d it suffices to cover the residues in the first d rows and
propagate them every d rows. Monotone columns bound consecutive gaps. -/
namespace Erdos142LocalRows
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2300000

def holes (p L : ℕ) (c : ℕ → ℕ) := (range L).image (fun i => i*p+c i)

theorem residue_gap {d x y : ℕ} (apart : x < y) (same : x ≡ y [MOD d]) : x+d ≤ y := by
  have dv := (Nat.modEq_iff_dvd' apart.le).mp same
  have low := Nat.le_of_dvd (by omega) dv;omega

theorem local_hitting {p L : ℕ} {c : ℕ → ℕ} (lp : L < p)
    (col : ∀ i,i < L → 1 ≤ c i ∧ c i ≤ p)
    (down : ∀ i k,i ≤ k → k < L → c k ≤ c i)
    (initial : ∀ d,0 < d → d ≤ L → ((range d).image (fun i => (i*p+c i)%d))=range d)
    (period : ∀ i d,0 < d → i+d < L → i*p+c i ≡ (i+d)*p+c (i+d) [MOD d]) :
    hits p (L*p) (holes p L c) := by
  classical
  rintro ⟨a,d⟩ ⟨apos,dp,last_⟩
  change 1 ≤ a at apos
  change a+(p-1)*d ≤ L*p at last_
  change 0 < d at dp
  have pp : 0 < p := by omega
  have dim : (p-1)*d+d=p*d := by rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  have small : d ≤ L := by
    by_contra! gt
    have prod := Nat.mul_le_mul_left (p-1) (show L+1 ≤ d by omega)
    have grid := congrArg (L*·) (show p-1+1=p by omega)
    rw [Nat.mul_add,Nat.mul_one] at grid
    rw [Nat.mul_succ,Nat.mul_comm (p-1) L] at prod
    omega
  let y (i : ℕ) := i*p+c i
  let U := (range L).filter (fun i => y i < a+p*d ∧ y i ≡ a [MOD d])
  have nonempty : U.Nonempty := by
    have mem : a%d∈range d := mem_range.mpr (Nat.mod_lt _ dp)
    rw [←initial d dp small] at mem
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    have id_ := mem_range.mp hi
    have bounds := col i (by omega)
    have left_ := Nat.mul_le_mul_right p (show i+1 ≤ d by omega)
    rw [Nat.succ_mul,Nat.mul_comm d p] at left_
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by dsimp [y];omega,eq⟩⟩
  let i:=U.max' nonempty
  obtain ⟨ir,upper,same⟩ := mem_filter.mp (max'_mem U nonempty)
  change i∈range L at ir
  change y i < a+p*d at upper
  change y i ≡ a [MOD d] at same
  have il := mem_range.mp ir
  have low : a ≤ y i := by
    by_contra! below
    have sep := residue_gap below same
    by_cases more : i+d < L
    · have desc := down i (i+d) (Nat.le_add_right ..) more
      have next : y (i+d) ≤ y i+p*d := by dsimp [y];rw [Nat.add_mul,Nat.mul_comm d p];omega
      have jm : i+d∈U := mem_filter.mpr ⟨mem_range.mpr more,by omega,(period i d dp more).symm.trans same⟩
      have stop : i+d ≤ i := le_max' _ _ jm;omega
    · have ge := Nat.mul_le_mul_right p (show L ≤ i+d by omega)
      rw [Nat.add_mul,Nat.mul_comm d p] at ge
      have ci := (col i il).1
      dsimp only [y] at sep;omega
  obtain ⟨t,eq⟩ := (Nat.modEq_iff_dvd' low).mp same.symm
  rw [Nat.mul_comm d t] at eq
  have idx : a+t*d=y i := by omega
  have short : t < p := by
    by_contra! gt
    have mul := Nat.mul_le_mul_right d gt;omega
  exact ⟨t,short,by change a+t*d∈_;rw [idx];exact mem_image_of_mem _ ir⟩

theorem generated_run {p L : ℕ} {c : ℕ → ℕ} (pp : 0 < p)
    (col : ∀ i,i < L → 1 ≤ c i ∧ c i ≤ p) : SingletonRun p 0 L (holes p L c) c := by
  refine ⟨col,?_⟩
  intro i hi;simp only [Nat.zero_add];ext y
  constructor
  · intro hy
    obtain ⟨site,loc⟩ := mem_inter.mp hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp site
    have tc := col t (mem_range.mp ht)
    have pos : 1 ≤ t*p+c t := by omega
    have eq := (row_iff pp pos).mpr (by simpa only [Nat.add_one_le_iff] using mem_Icc.mp loc)
    have fixed := fixed_row (i:=t) pp tc.1 tc.2
    have same : t=i := fixed.symm.trans eq
    simp [same]
  · intro hy;rw [mem_singleton.mp hy]
    have c1 := col i hi
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_range.mpr hi),mem_Icc.mpr
      ⟨by omega,by rw [Nat.succ_mul];omega⟩⟩

theorem local_iff {p L : ℕ} {c : ℕ → ℕ} (lp : L < p)
    (col : ∀ i,i < L → 1 ≤ c i ∧ c i ≤ p) :
    hits p (L*p) (holes p L c) ↔
    (∀ i k,i ≤ k → k < L → c k ≤ c i) ∧
    (∀ d,0 < d → d ≤ L → ((range d).image (fun i => (i*p+c i)%d))=range d) ∧
    (∀ i d,0 < d → i+d < L → i*p+c i ≡ (i+d)*p+c (i+d) [MOD d]) := by
  constructor
  · intro hit
    have pp : 0 < p := by omega
    have run := generated_run pp col
    have room : (0+L)*p ≤ L*p := by simp
    have tr := run_trace pp room hit run
    refine ⟨tr.decreasing,?_,?_⟩
    · intro d dp ds
      simpa only [Nat.zero_add] using run_residue_image pp room hit run (a:=0) dp (by simpa using ds)
    · intro i d dp small
      have down := tr.decreasing i (i+d) (Nat.le_add_right ..) small
      have eq := (Nat.modEq_iff_dvd' down).mpr (tr.divisible i d dp small)
      have s := (eq.symm.add_left (i*p))
      simpa [Nat.add_mul,Nat.add_mod,Nat.mul_comm d p,Nat.ModEq] using s
  · rintro ⟨down,initial,period⟩
    exact local_hitting lp col down initial period

#print axioms local_iff
end Erdos142LocalRows
