import ExcessoNasJanelas
import RigidezDeUmaLinhaLonga

/-! In actual consecutive rows meeting each progression, one hole per row
produces the trace and the residue budget used by the rigidity lemma. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2000000

structure SingletonRun (p u L : ℕ) (H : Finset ℕ) (col : ℕ → ℕ) : Prop where
  columns : ∀ i,i < L → 1 ≤ col i ∧ col i ≤ p
  unique : ∀ i,i < L → rowHoles p (u+i) H = {(u+i)*p+col i}

theorem singleton_run_choice {p u L : ℕ} {H : Finset ℕ}
    (one : ∀ i,i < L → (rowHoles p (u+i) H).card=1) : ∃ col,SingletonRun p u L H col := by
  classical
  have pick (i : ℕ) (h : i < L) := card_eq_one.mp (one i h)
  let x (i : ℕ) := if h : i < L then (pick i h).choose else 0
  let col (i : ℕ) := x i-(u+i)*p
  have only_ (i : ℕ) (hi : i < L) : rowHoles p (u+i) H={x i} := by
    simpa only [x,dif_pos hi] using (pick i hi).choose_spec
  have location (i : ℕ) (hi : i < L) : (u+i)*p < x i ∧ x i ≤ (u+i+1)*p := by
    have z : x i∈rowHoles p (u+i) H := by rw [only_ i hi];simp
    exact mem_Icc.mp (mem_inter.mp z).2
  refine ⟨col,⟨?_,?_⟩⟩
  · intro i hi
    have loc := location i hi
    rw [Nat.succ_mul] at loc;dsimp only [col];omega
  · intro i hi
    have loc := location i hi
    rw [only_ i hi,show (u+i)*p+col i=x i by dsimp only [col];omega]

theorem run_site {p u L i : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (h : SingletonRun p u L H col) (hi : i < L) : (u+i)*p+col i∈H := by
  have z : (u+i)*p+col i∈rowHoles p (u+i) H := by rw [h.unique i hi];simp
  exact (mem_inter.mp z).1

theorem run_row {p u L i : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (h : SingletonRun p u L H col) (hi : i < L) : row p ((u+i)*p+col i)=u+i := by
  obtain ⟨lo,high⟩ := h.columns i hi
  apply (row_iff pp (by omega)).mpr
  rw [Nat.succ_mul];omega

theorem run_trace {p N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ} (pp : 0 < p)
    (fits : (u+L)*p ≤ N) (hit : hits p N H) (h : SingletonRun p u L H col) : Trace p L col := by
  let x (i : ℕ) := (u+i)*p+col i
  have identify {i y : ℕ} (hi : i < L) (hy : y∈H) (lo : (u+i)*p < y) (hi' : y ≤ (u+i+1)*p) : y=x i := by
    have mem : y∈rowHoles p (u+i) H := mem_inter.mpr ⟨hy,mem_Icc.mpr ⟨lo,hi'⟩⟩
    simpa only [h.unique i hi,mem_singleton] using mem
  have step (i : ℕ) (hi : i+1 < L) : col (i+1) ≤ col i := by
    by_contra! rise
    obtain ⟨ci,cp⟩ := h.columns i (by omega)
    obtain ⟨_,np⟩ := h.columns (i+1) hi
    have limit := (Nat.mul_le_mul_right p (show u+i+2 ≤ u+L by omega)).trans fits
    have split_ : (u+i+1)*p=(u+i)*p+p := Nat.succ_mul ..
    have split2 : (u+i+2)*p=(u+i+1)*p+p := Nat.succ_mul ..
    have ok : valid p N (x i+1,1) := by
      change 1 ≤ x i+1 ∧ 0 < 1 ∧ x i+1+(p-1)*1 ≤ N
      dsimp only [x];simp only [Nat.mul_one];omega
    obtain ⟨r,rr,hr⟩ := hit _ ok
    let y := x i+1+r
    have hy : y∈H := by simpa [sites,y] using hr
    by_cases before : y ≤ (u+i+1)*p
    · have eq := identify (i:=i) (by omega) hy (by dsimp only [y,x];omega) before
      dsimp only [y] at eq;omega
    · have eq := identify (i:=i+1) hi hy (by rw [show u+(i+1)=u+i+1 by omega];omega) (by rw [show u+(i+1)+1=u+i+2 by omega];dsimp only [y,x];omega)
      dsimp only [y,x] at eq;rw [show u+(i+1)=u+i+1 by omega] at eq;omega
  have decreasing (i v : ℕ) (iv : i ≤ v) (vl : v < L) : col v ≤ col i := by
    induction v with
    | zero =>
      have eq : i=0 := by omega
      simp [eq]
    | succ v ih =>
      by_cases eq : i=v+1
      · rw [eq]
      · exact (step v vl).trans (ih (by omega) (by omega))
  have full (i d : ℕ) (dp : 0 < d) (end_ : i+d ≤ L) :
      (range d).image (fun t => (x (i+t))%d)=range d := by
    let start := (u+i)*p
    have edge : start+p*d=(u+i+d)*p := by dsimp [start];ring
    have bound := (Nat.mul_le_mul_right p (show u+i+d ≤ u+L by omega)).trans fits
    have eq := full_residues pp dp (show start+p*d ≤ N by rwa [edge]) hit
    apply Subset.antisymm
    · intro z hz;obtain ⟨v,_,rfl⟩ := mem_image.mp hz;exact mem_range.mpr (Nat.mod_lt _ dp)
    · intro z hz
      rw [←eq] at hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have pos := (mem_Icc.mp (mem_inter.mp hy).2).1
      have pos' : 1 ≤ y := by omega
      have win : y∈window p (u+i) d H := by simpa only [window,start,edge] using hy
      obtain ⟨hitY,lo,high⟩ := (window_iff pp pos').mp win
      let t := row p y-(u+i)
      have rt : row p y = u+(i+t) := by dsimp [t];omega
      have r := (row_iff pp pos').mp rt
      have same := identify (i:=i+t) (by omega) hitY r.1 r.2
      exact mem_image.mpr ⟨t,mem_range.mpr (by omega),congrArg (·%d) same.symm⟩
  refine ⟨h.columns,decreasing,?_⟩
  intro i d dp last
  exact (column_congruence col full dp last).symm.dvd'

theorem run_tail_cap {p N u L a q j : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (h : SingletonRun p u L H col) (space : p*(p-1) ≤ N) (hit : hits p N H)
    (budget : H.card ≤ p+j-2) (qp : 0 < q) (qs : q < p) (al : a < L)
    (slope : ∀ v,a ≤ v → v < L → col v+(v-a)*q=col a) : L-a ≤ q+j-1 := by
  classical
  let d := p-q
  have dp : 0 < d := by dsimp [d];omega
  let x (v : ℕ) := (u+v)*p+col v
  let I := Ico (a+1) L
  let S := I.image x
  have all : range d ⊆ H.image (·%d) := by
    have end_ := (Nat.mul_le_mul_left p (show d ≤ p-1 by dsimp [d];omega)).trans space
    have full := full_residues (by omega) dp (start:=0) (by simpa using end_) hit
    rw [←full];exact image_subset_image inter_subset_left
  have site {i : ℕ} (hi : i<L) : x i∈H := run_site h hi
  have idx {i : ℕ} (hi : i<L) : row p (x i)=u+i := run_row (by omega) h hi
  have inj : Set.InjOn x (I:Set ℕ) := by
    intro i hi v hv eq
    have rr := congrArg (row p) eq
    rw [idx (mem_Ico.mp hi).2,idx (mem_Ico.mp hv).2] at rr;omega
  have first : x a∉S := by
    intro mem;obtain ⟨v,iv,eq⟩ := mem_image.mp mem
    have rr := congrArg (row p) eq
    obtain ⟨lo,hi⟩ := mem_Ico.mp iv
    rw [idx hi,idx al] at rr;omega
  have sub : S ⊆ H := by intro y hy;obtain ⟨i,hi,rfl⟩ := mem_image.mp hy;exact site (mem_Ico.mp hi).2
  have residue (v : ℕ) (av : a ≤ v) (vl : v < L) : x v%d=x a%d := by
    have line := slope v av vl
    have diff : (u+v)*p=(u+a)*p+(v-a)*p := by rw [←Nat.add_mul];congr 1;omega
    have delta := congrArg ((v-a)*·) (show d+q=p by dsimp [d];omega)
    simp only [Nat.mul_add] at delta
    have eq : x v=x a+(v-a)*d := by dsimp only [x];omega
    simp [eq,Nat.add_mod]
  have clean : range d ⊆ (H\S).image (·%d) := by
    intro z hz;obtain ⟨y,hy,rfl⟩ := mem_image.mp (all hz)
    by_cases ys : y∈S
    · obtain ⟨v,iv,rfl⟩ := mem_image.mp ys
      obtain ⟨lo,hi⟩ := mem_Ico.mp iv
      exact mem_image.mpr ⟨x a,mem_sdiff.mpr ⟨site al,first⟩,(residue v (by omega) hi).symm⟩
    · exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,ys⟩,rfl⟩
  have n := (card_le_card clean).trans card_image_le
  have count := card_sdiff_add_card_eq_card sub
  have size : S.card=L-(a+1) := by dsimp only [S,I] at *;rw [card_image_of_injOn inj,Nat.card_Ico]
  rw [card_range] at n;rw [size] at count;dsimp only [d] at n;omega

/-- A sufficiently long interval of one-hole rows in any affordable
transversal uses the same column in every row. -/
theorem actual_long_column {p N u L t j : ℕ} {H : Finset ℕ} (pp : 0 < p)
    (fits : (u+L)*p ≤ N) (space : p*(p-1) ≤ N) (hit : hits p N H)
    (budget : H.card ≤ p+j-2) (root : p ≤ t*t) (long : 8*(t+j+1) ≤ L)
    (one : ∀ i,i < L → (rowHoles p (u+i) H).card=1) :
    ∃ b,1 ≤ b ∧ b ≤ p ∧ ∀ i,i < L → (u+i)*p+b∈H := by
  obtain ⟨col,h⟩ := singleton_run_choice one
  have const := long_constant (run_trace pp fits hit h) root long (fun _ _ pos small al slope =>
    run_tail_cap h space hit budget pos small al slope)
  obtain ⟨lo,hi⟩ := h.columns 0 (by omega)
  refine ⟨col 0,lo,hi,?_⟩
  intro i il;rw [←const i il];exact run_site h il

#print axioms actual_long_column
end Erdos142PrimeRigidity
