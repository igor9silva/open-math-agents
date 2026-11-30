import LeituraDasIncidencias
import UnicidadeDoSaldoInteiro

/-! A pointwise upper bound for a polynomial on a finite progression-free
window also bounds its affine average in the cyclic group. -/
namespace Erdos142LocalMoments
open Finset Erdos142Gram Erdos142Gram101 Erdos142Reduction Erdos142AffineMoments Erdos142AffinePatterns
open Erdos142SignedLedger
set_option maxHeartbeats 1500000

def encode : ℕ → (ℕ→Bool) → ℕ
  | 0,_ => 0
  | n+1,f => Nat.bit (f 0) (encode n (fun i => f (i+1)))

theorem code_lt (n : ℕ) (f : ℕ→Bool) : encode n f<2^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => f (i+1))
    cases v : f 0 <;> simp [encode,v,Nat.bit,pow_succ] <;> omega

theorem code_bit (n : ℕ) (f : ℕ→Bool) {i : ℕ} (hi : i<n) :
    (encode n f).testBit i=f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [encode]
    | succ i => simpa only [encode,Nat.testBit_bit_succ] using ih (fun j => f (j+1)) (by omega : i<n)

structure Piece where
  mask : ℕ
  weight : ℤ
  affine : ℕ
deriving Repr,DecidableEq

def sites (n mask : ℕ) : Finset K :=
  ((range n).filter (fun i => mask.testBit i=true)).image (fun t : ℕ => (t:K))
def localValue (ts : List Piece) (word : ℕ) : ℤ :=
  (ts.map (fun t => if t.mask &&& word=t.mask then t.weight else 0)).sum
def localLedger (ts : List Piece) : List (Term 437) :=
  ts.map (fun t => (tag t.affine,-t.weight))
def forbidden (steps : List (ℕ×ℕ)) (w : ℕ) := steps.any (fun s =>
  w.testBit s.1 && w.testBit (s.1+s.2) && w.testBit (s.1+2*s.2) && w.testBit (s.1+3*s.2))
def mark (A : Finset K) (p : K×K) (i : ℕ) := decide (p.1*(i:K)+p.2∈A)

theorem mask_iff {n mask : ℕ} (f : ℕ→Bool) (small : mask<2^n) :
   mask &&& encode n f=mask ↔ ∀ i<n,mask.testBit i=true → f i=true := by
  constructor
  · intro eq i hi bit
    have h := congrArg (fun x : ℕ => x.testBit i) eq
    simpa only [Nat.testBit_and,code_bit n f hi,bit,Bool.true_and] using h
  · intro all
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i<n
    · rw [code_bit n f hi]
      cases bit : mask.testBit i with
      | false => simp
      | true => simp [all i hi bit]
    · have off : mask.testBit i=false :=
        Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
      simp [off]

theorem mono (A : Finset K) (p : K×K) (n mask : ℕ) (small : mask<2^n) :
    incidence A (sites n mask) p =
      (if mask &&& encode n (mark A p)=mask then (1:ℤ) else 0) := by
  have yes : transform (sites n mask) p.1 p.2⊆A ↔ ∀ i<n,mask.testBit i=true → mark A p i=true := by
    constructor
    · intro sub i hi bit
      apply decide_eq_true
      exact sub (mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi,bit⟩)))
    · intro f x hx
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
      obtain ⟨hin,bit⟩:=mem_filter.mp hi
      exact of_decide_eq_true (f i (mem_range.mp hin) bit)
  simp only [incidence,yes,mask_iff _ small]

theorem no_bad (A : Finset K) (safe : Free A) (n : ℕ) (steps : List (ℕ×ℕ))
    (valid : ∀ s∈steps,s.1+3*s.2<n ∧ (s.2:K)≠0) (u v : K) (nz : u≠0) :
    forbidden steps (encode n (mark A (u,v)))=false := by
  apply List.any_eq_false.mpr
  rintro ⟨a,d⟩ hs
  obtain ⟨cap,nd⟩:=valid (a,d) hs
  change a+3*d<n at cap
  change (d:K)≠0 at nd
  simp only [Bool.and_eq_true_iff]
  intro bad
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩:=bad
  simp only [code_bit n _ (show a<n by omega),code_bit n _ (show a+d<n by omega),
    code_bit n _ (show a+2*d<n by omega),code_bit n _ cap,mark,decide_eq_true_eq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h0 h1 h2 h3
  apply safe (u*(a:K)+v) (u*(d:K)) (mul_ne_zero nz nd)
  exact ⟨h0,by convert h1 using 1 <;> ring,by convert h2 using 1 <;> ring,
    by convert h3 using 1 <;> ring⟩

theorem local_cons (t : Piece) (ts : List Piece) (z : Shape→ℤ) :
    value (localLedger (t::ts)) z = -t.weight*z (tag t.affine)+value (localLedger ts) z := by
  simp [value,localLedger]

theorem average (rep : Shape→Finset K) (A : Finset K) (n : ℕ) (ts : List Piece)
    (valid : ∀ t∈ts,t.mask<2^n ∧ witness rep (sites n t.mask) t.affine=true) :
    value (localLedger ts) (fun i => count A (rep i)) =
    -total (fun p : K×K => localValue ts (encode n (mark A p))) := by
  induction ts with
  | nil => simp [value,localLedger,localValue,total]
  | cons t ts ih =>
    obtain ⟨size,aff⟩:=valid t (by simp)
    have rest:=ih (fun s hs => valid s (List.mem_cons_of_mem _ hs))
    have term (p : K×K) :
        (if t.mask &&& encode n (mark A p)=t.mask then t.weight else 0) =
          t.weight * incidence A (sites n t.mask) p := by
      rw [mono A p _ _ size]
      split <;> simp
    have add (p : K×K) :
        localValue (t::ts) (encode n (mark A p)) =
          t.weight*incidence A (sites n t.mask) p + localValue ts (encode n (mark A p)) := by
      simp only [localValue,List.map_cons,List.sum_cons,term]
    rw [local_cons,rest,funext add,total_add,total_scale,count_of_witness rep A _ _ aff]
    ring

theorem local_lower (rep : Shape→Finset K) (A : Finset K) (safe : Free A)
    (n : ℕ) (ts : List Piece) (steps : List (ℕ×ℕ)) (bound : ℤ)
    (valid : ∀ t∈ts,t.mask<2^n ∧ witness rep (sites n t.mask) t.affine=true)
    (runs : ∀ s∈steps,s.1+3*s.2<n ∧ (s.2:K)≠0)
    (checked : ∀ w:Fin (2^n),forbidden steps w.val=false → localValue ts w.val≤bound) :
    -bound*10100 ≤ value (localLedger ts) (fun i => count A (rep i)) := by
  rw [average rep A n ts valid]
  have cap : total (fun p : K×K => localValue ts (encode n (mark A p))) ≤
      total (K:=K) (fun _ => bound) := by
    apply sum_le_sum;intro u hu
    apply sum_le_sum;intro v _
    exact checked ⟨_,code_lt n (mark A (u,v))⟩ (no_bad A safe n steps runs u v (mem_erase.mp hu).1)
  rw [total_const,ZMod.card] at cap
  norm_num at cap
  linarith

#print axioms local_lower
end Erdos142LocalMoments
