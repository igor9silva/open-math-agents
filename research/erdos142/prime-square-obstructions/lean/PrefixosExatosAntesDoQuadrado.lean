import UmaTrocaNoQuadradoPrimo

/-! A single finite set attains all prefix maxima through p(p−1). -/
namespace Erdos142PrimeSquare
open Finset Erdos142Seven Erdos142PrimeDigits Erdos142TernaryAssembly Erdos142PrefixCompactness Erdos142ScaleLoss
set_option maxHeartbeats 1700000

def periodicSet (p H : ℕ) : Finset ℕ := (Icc 1 H).filter (fun x => ¬p∣x)

theorem periodic_card (p n : ℕ) : (periodicSet p n).card=n-n/p := by
  have e : Icc 1 n=Ioc 0 n := by ext x; simp; omega
  have eq := (Icc 1 n).card_filter_add_card_filter_not (fun x => p∣x)
  have div : ((Icc 1 n).filter (fun x => p∣x)).card=n/p := by rw [e,Nat.Ioc_filter_dvd_card_eq_div]
  change _+(periodicSet p n).card=_ at eq
  simp only [Nat.card_Icc] at eq
  omega

theorem block_upper {p : ℕ} (hp : 1<p) (n : ℕ) : r p n≤n-n/p := by
  have cap : r p p ≤ p-1 := by
    obtain ⟨S,fit,free,sz⟩ := ProgressionProduct.extremizer hp p
    change S.card=r p p at sz
    have all := card_le_card fit
    simp only [Nat.card_Icc] at all
    by_contra! large
    have full : S=Icc 1 p := eq_of_subset_of_card_le fit (by simp; omega)
    apply (free_iff hp _).mp free 1 1 (by decide)
    intro i hi
    change 1+i*1∈S
    rw [full]; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have chunks := multiple_upper p (n/p) p hp
  have rest := interval_cap p (n%p)
  have size := Nat.div_add_mod n p
  have split := subadditive p ((n/p)*p) (n%p) hp
  rw [Nat.mul_comm p (n/p)] at size
  rw [size] at split
  have smaller := Nat.mul_le_mul_left (n/p) cap
  have total := congrArg ((n/p)*·) (Nat.sub_add_cancel (by omega : 1≤p))
  simp only [Nat.mul_add,Nat.mul_one] at total
  omega

theorem before_square_free {p : ℕ} (prime : p.Prime) :
    ((periodicSet p ((p-1)*p):Finset ℕ):Set ℕ).IsAPOfLengthFree p := by
  have hp := prime.one_lt
  apply (free_iff hp _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_filter.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_filter.mp (run (p-1) (by omega))).1).2
  have small : d<p := by
    by_contra! ge
    have h := Nat.mul_le_mul_left (p-1) ge
    omega
  have nd : ¬p∣d := fun div => (Nat.not_le_of_gt small) (Nat.le_of_dvd hd div)
  let : Fact p.Prime := ⟨prime⟩
  have dn : (d:ZMod p)≠0 := fun eq => nd ((ZMod.natCast_eq_zero_iff d p).mp eq)
  let x : ZMod p := -(a:ZMod p)/(d:ZMod p)
  have h : (a:ZMod p)+x*d=0 := by dsimp [x]; field_simp; ring
  apply (mem_filter.mp (run x.val x.val_lt)).2
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rwa [ZMod.natCast_zmod_val]

theorem exact_until_square {p : ℕ} (prime : p.Prime) (n : ℕ) (hn : n≤(p-1)*p) :
    count (periodicSet p ((p-1)*p):Set ℕ) n = r p n ∧ r p n=n-n/p := by
  have eq : prefixSet (periodicSet p ((p-1)*p):Set ℕ) n=periodicSet p n := by
    ext x
    simp only [in_prefix,mem_coe,periodicSet,mem_filter,mem_Icc]
    omega
  have size : count (periodicSet p ((p-1)*p):Set ℕ) n=n-n/p := by
    rw [count,eq,periodic_card]
  have low := free_count_le (before_square_free prime) n
  have hi := block_upper prime.one_lt n
  omega

#print axioms exact_until_square
end Erdos142PrimeSquare
