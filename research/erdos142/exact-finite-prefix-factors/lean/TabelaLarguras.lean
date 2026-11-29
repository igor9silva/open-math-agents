import Fibras101
import Mathlib.Data.Finset.Sort

/-! A table of shorter interval lower widths prunes a sorted extension search. A successful
check gives an upper bound on the ordinary four-progression extremal function. -/
namespace Erdos142IntervalSearch
open Finset Erdos142FiberBounds
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

def Valid (width : ℕ → ℕ) := ∀ k n, k≤r4 n → width k≤n

private theorem local_width {w : ℕ → ℕ} (valid : Valid w) {S : Finset ℕ}
    (free : (S : Set ℕ).IsAPOfLengthFree 4) (l : List ℕ) (nd : l.Nodup)
    (hs : ∀ z∈l, z∈S) (a n : ℕ) (room : ∀ z∈l, a≤z ∧ z<a+n) : w l.length≤n := by
  let T := l.toFinset.image (fun x => x-a)
  have sub : T⊆range n := by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨_,hi⟩ := room x (List.mem_toFinset.mp hx)
    exact mem_range.mpr (by omega)
  have back {y : ℕ} (h : y∈T) : y+a∈S := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have mem := List.mem_toFinset.mp hx
    simpa only [Nat.sub_add_cancel (room x mem).1] using hs x mem
  have good : (T : Set ℕ).IsAPOfLengthFree 4 := by
    apply (Erdos142Seven.free_iff (by decide : 1<4) _).mpr
    intro b d hd run
    apply (Erdos142Seven.free_iff (by decide : 1<4) _).mp free (b+a) d hd
    intro i hi
    change b+a+i*d∈S
    rw [show b+a+i*d=b+i*d+a by omega]
    exact back (run i hi)
  have sz : T.card=l.length := by
    calc
      _ = l.toFinset.card := card_image_of_injOn (by
        intro x hx y hy eq
        have := (room x (List.mem_toFinset.mp hx)).1
        have := (room y (List.mem_toFinset.mp hy)).1
        change x-a=y-a at eq
        omega)
      _ = _ := List.toFinset_card_of_nodup nd
  exact valid _ _ (sz ▸ range_le sub good)

/-- Earliest possible next position given the widths of every suffix already chosen. -/
def floorAt (w : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => max (y+w (ys.length+2)-1) (floorAt w ys)

private theorem floor_ok {w : ℕ → ℕ} (valid : Valid w) {S : Finset ℕ}
    (free : (S : Set ℕ).IsAPOfLengthFree 4) (past : List ℕ) (x : ℕ)
    (ordered : (past++[x]).Pairwise (·<·)) (hs : ∀ z∈past++[x], z∈S) :
    floorAt w past≤x := by
  induction past with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    have all := List.pairwise_cons.mp ordered
    have lt := (List.pairwise_append.mp ordered).2.2
    have below : y<x := lt y (by simp) x (by simp)
    have bound := local_width valid free ((y::ys)++[x]) (List.Pairwise.nodup ordered) hs y
      (x+1-y) (by
        intro z hz
        have lo : y≤z := by
          rcases List.mem_cons.mp hz with h|h
          · omega
          · exact (all.1 z h).le
        have hi : z≤x := by
          rcases List.mem_append.mp hz with h|h
          · exact (lt z h x (by simp)).le
          · exact (List.mem_singleton.mp h).le
        omega)
    simp only [List.length_append,List.length_cons,List.length_nil] at bound
    change w (ys.length+2)≤x+1-y at bound
    apply max_le (show y+w (ys.length+2)-1≤x by omega)
    exact ih all.2 (fun z hz => hs z (List.mem_cons_of_mem y hz))

def safeNext (mask x : ℕ) : Bool :=
  (List.range (x/3)).all (fun i =>
    let d := i+1
    !(mask.testBit (x-d) && mask.testBit (x-2*d) && mask.testBit (x-3*d)))

private theorem safe_next {S : Finset ℕ} {mask x : ℕ} (free : (S : Set ℕ).IsAPOfLengthFree 4)
    (hx : x∈S) (bits : ∀ z, mask.testBit z=true → z∈S) : safeNext mask x=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  simp only [Bool.not_eq_true',Bool.and_eq_false_imp]
  intro together
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp together
  cases third : mask.testBit (x-3*(i+1)) with
  | false => rfl
  | true =>
    exfalso
    have run := (Erdos142Seven.free_iff (by decide : 1<4) _).mp free
      (x-3*(i+1)) (i+1) (by omega)
    apply run
    intro j hj
    change x-3*(i+1)+j*(i+1)∈S
    interval_cases j
    · simpa using bits _ third
    · simpa only [one_mul,show x-3*(i+1)+(i+1)=x-2*(i+1) by omega] using bits _ second
    · simpa only [show x-3*(i+1)+2*(i+1)=x-(i+1) by omega] using bits _ first
    · simpa only [Nat.sub_add_cancel (show 3*(i+1)≤x by omega)] using hx

def walk (w : ℕ → ℕ) (n : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | rem+1, past, mask =>
    let start := max (floorAt w past) (past.getLast?.elim 0 (·+1))
    let stop := min n (n+1-w (rem+1))
    (List.range (stop-start)).all (fun i =>
      let x := start+i
      !safeNext mask x || walk w n rem (past++[x]) (mask ||| 2^x))

private theorem member_last {l : List ℕ} {v : ℕ} (h : l.getLast?=some v) : v∈l := by
  obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

private theorem witness_fails {w : ℕ → ℕ} (valid : Valid w) {S : Finset ℕ} {n : ℕ}
    (free : (S : Set ℕ).IsAPOfLengthFree 4) (future past : List ℕ) (mask : ℕ)
    (ordered : (past++future).Pairwise (·<·)) (hs : ∀ z∈past++future, z∈S)
    (room : ∀ z∈future, z<n) (bits : ∀ z, mask.testBit z=true → z∈S) :
    walk w n future.length past mask=false := by
  induction future generalizing past mask with
  | nil => rfl
  | cons x rest ih =>
    have ⟨op,ofut,cross⟩ := List.pairwise_append.mp ordered
    have upper := List.pairwise_cons.mp ofut
    have pastx : (past++[x]).Pairwise (·<·) :=
      List.pairwise_append.mpr ⟨op,by simp,by
        intro y hy v hv
        simp only [List.mem_singleton.mp hv]
        exact cross y hy x (by simp)⟩
    have included : ∀ z∈past++[x], z∈S := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact hs z (List.mem_append_left _ h)
      · have := List.mem_singleton.mp h
        subst z
        exact hs x (by simp)
    have hx := included x (by simp)
    have nlt := room x (by simp)
    have first := floor_ok valid free past x pastx included
    have first' : past.getLast?.elim 0 (·+1)≤x := by
      cases eq : past.getLast? with
      | none => exact Nat.zero_le _
      | some a => exact cross a (member_last eq) x (by simp)
    let start := max (floorAt w past) (past.getLast?.elim 0 (·+1))
    let stop := min n (n+1-w (rest.length+1))
    have low : start≤x := max_le first first'
    have high : x<stop := by
      have b := local_width valid free (x::rest) (List.Pairwise.nodup ofut)
        (fun z hz => hs z (List.mem_append_right _ hz)) x (n-x) (by
          intro z hz
          have h := room z hz
          rcases List.mem_cons.mp hz with rfl|h'
          · omega
          · have hh := upper.1 z h'
            omega)
      change w (rest.length+1)≤n-x at b
      exact lt_min nlt (by omega)
    have tail := ih (past++[x]) (mask ||| 2^x) (by simpa using ordered)
      (by simpa using hs) (fun z hz => room z (by simp [hz])) (by
        intro z h
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
        rcases h with h|rfl
        · exact bits z h
        · exact hx)
    have clear := safe_next free hx bits
    change (List.range (stop-start)).all (fun i =>
      !safeNext mask (start+i) ||
      walk w n rest.length (past++[start+i]) (mask ||| 2^(start+i)))=false
    apply Bool.eq_false_iff.mpr
    intro all
    have branch := List.all_eq_true.mp all (x-start) (List.mem_range.mpr (by omega))
    simp [show start+(x-start)=x by omega,clear,tail] at branch

theorem exclude {w : ℕ → ℕ} (valid : Valid w) (n k : ℕ) (checked : walk w n k [] 0=true) :
    r4 n<k := by
  by_contra! large
  obtain ⟨A,room,free,sz⟩ := range_attained n
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq (show k≤A.card by omega)
  let l := T.sort (·≤·)
  have len : l.length=k := by simpa [l] using count
  have fail := witness_fails valid free (n:=n) l [] 0 (by simpa [l] using T.sortedLT_sort.pairwise)
    (by simpa [l] using (fun _ (h : _∈T) => sub h)) (by simpa [l] using (fun z (hz : z∈T) => mem_range.mp (room (sub hz))))
    (by simp)
  rw [len,checked] at fail
  contradiction

#print axioms exclude
end Erdos142IntervalSearch
