import RigidezDeUmPrefixoGuloso

/-! The forced initial grid for even lengths m+1, up to q·m, when all steps below q are units modulo m. -/
namespace Erdos142EvenGrid
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142GreedyPrefix
set_option maxHeartbeats 1800000

def markers (m t : ℕ) := (Icc 1 t).image (fun j : ℕ => 1+j*m)
def initial (m q : ℕ) := Icc 1 (q*m) \ markers m (q-1)

theorem cross_one {m a d : ℕ} (hm : 0 < m) (ha : 1≤a) (cop : d.Coprime m) :
    ∃ i < m, ∃ j : ℕ,a+i*d=1+j*m := by
  let : NeZero m := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d cop
  let i : ZMod m := -((a-1:ℕ):ZMod m)*↑(u⁻¹)
  have eq : i*(d:ZMod m) = -((a-1:ℕ):ZMod m) := by
    dsimp [i]
    rw [← ZMod.coe_unitOfCoprime d cop]
    change -((a-1:ℕ):ZMod m)*↑(u⁻¹)*↑u = -((a-1:ℕ):ZMod m)
    simp [mul_assoc]
  have div : m∣(a-1)+i.val*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val,eq,add_neg_cancel]
  obtain ⟨j,div⟩ := div
  rw [Nat.mul_comm m j] at div
  exact ⟨i.val,i.val_lt,j,by omega⟩

theorem initial_free {m q : ℕ} (hm : 1 < m) (hq : 1 < q)
    (units : ∀ d,0 < d → d < q → d.Coprime m) : ((initial m q:Finset ℕ):Set ℕ).IsAPOfLengthFree (m+1:ℕ) := by
  apply (free_iff (show 1 < m+1 by omega) _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_sdiff.mp (run m (by omega))).1).2
  have small : d < q := by
    by_contra! ge
    have bound := Nat.mul_le_mul_left m ge
    rw [Nat.mul_comm m q] at bound
    omega
  obtain ⟨i,im,j,eq⟩ := cross_one (by omega) lo (units d hd small)
  have below := Nat.mul_le_mul_right d im.le
  have jq : j < q := by
    by_contra! ge
    have surplus :=  Nat.mul_le_mul_right m ge
    omega
  by_cases zero : j=0
  · have start : a=1 := by simp [zero] at eq; omega
    apply (mem_sdiff.mp (run m (by omega))).2
    exact mem_image.mpr ⟨d,mem_Icc.mpr ⟨by omega,by omega⟩,by rw [start,Nat.mul_comm m d]⟩
  · apply (mem_sdiff.mp (run i (by omega))).2
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩

theorem initial_covers {m q : ℕ} (hm : 1 < m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) : Saturated (m+1) (q*m) (initial m q) := by
  intro x hx xh out
  have loc : x∈Icc 1 (q*m) := mem_Icc.mpr ⟨hx,xh⟩
  have hole : x∈markers m (q-1) := by
    by_contra inside
    exact out (mem_sdiff.mpr ⟨loc,inside⟩)
  obtain ⟨j,span,eq⟩ := mem_image.mp hole
  obtain ⟨j1,jq⟩ := mem_Icc.mp span
  change 1+j*m=x at eq
  refine ⟨1,j,by decide,by omega,by simpa [Nat.mul_comm m j] using eq,?_⟩
  intro i lim
  have im : i < m := by omega
  have before := Nat.mul_lt_mul_of_pos_right im j1
  rw [Nat.mul_comm m j] at before
  apply mem_sdiff.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  intro mark
  obtain ⟨b,extent,same⟩ := mem_image.mp mark
  have b1 := (mem_Icc.mp extent).1
  change 1+b*m=1+i*j at same
  have div : m∣i*j := ⟨b,by rw [Nat.mul_comm m b]; omega⟩
  have di : m∣i := (units j j1 (by omega)).symm.dvd_of_dvd_mul_right div
  by_cases zero : i=0
  · have nz := Nat.mul_pos b1 (by omega : 0 < m)
    simp [zero] at same
    omega
  · exact (Nat.not_le_of_gt im) (Nat.le_of_dvd (by omega) di)

theorem forced_markers {m q H : ℕ} (hm : 1 < m) (hq : 1 < q)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (room : q*m≤H) {A : Set ℕ}
    (free : A.IsAPOfLengthFree (m+1:ℕ)) (perfect : ∀ n≤H,r (m+1) n≤count A n) :
    ∀ j,1≤j → j < q → 1+j*m∉A := by
  intro j j1 jq taken
  have eq := agrees (show 1 < m+1 by omega) (initial_free hm hq units) (initial_covers hm units) free
    (fun n hn _ => perfect n (hn.trans room)) (q*m) le_rfl
  have bound := Nat.mul_le_mul_right m (show j+1≤q by omega)
  rw [Nat.succ_mul] at bound
  have used : 1+j*m∈prefixSet A (q*m) := in_prefix.mpr ⟨⟨by omega,by omega⟩,taken⟩
  rw [eq] at used
  exact (mem_sdiff.mp (in_prefix.mp used).2).2 (mem_image.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,rfl⟩)

#print axioms forced_markers
end Erdos142EvenGrid
