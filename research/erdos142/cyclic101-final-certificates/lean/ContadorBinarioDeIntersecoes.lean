import Mathlib

/-! A five-bit counter evaluated independently at each bit of a natural number. -/
namespace Erdos142OverlapCounter
structure Planes where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def addMask (m : ℕ) (p : Planes) : Planes :=
  let q := m &&& p.a
  let r := q &&& p.b
  let s := r &&& p.c
  let t := s &&& p.d
  ⟨p.a ^^^ m,p.b ^^^ q,p.c ^^^ r,p.d ^^^ s,p.e ^^^ t⟩

def val5 (a b c d e : Bool) : ℕ :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat

def value (p : Planes) (v : ℕ) :=
  val5 (p.a.testBit v) (p.b.testBit v) (p.c.testBit v) (p.d.testBit v) (p.e.testBit v)

private theorem add_bit : ∀ a b c d e x : Bool,
    val5 (a ^^ x) (b ^^ (x && a)) (c ^^ ((x && a) && b))
      (d ^^ (((x && a) && b) && c)) (e ^^ ((((x && a) && b) && c) && d)) =
      (val5 a b c d e + x.toNat)%32 := by decide

theorem value_add (m : ℕ) (p : Planes) (v : ℕ) :
    value (addMask m p) v = (value p v+(m.testBit v).toNat)%32 := by
  simp only [value,addMask,Nat.testBit_and,Nat.testBit_xor]
  exact add_bit _ _ _ _ _ _

def pack : List ℕ → Planes
  | [] => ⟨0,0,0,0,0⟩
  | m::ms => addMask m (pack ms)

theorem read_pack (ms : List ℕ) (v : ℕ) (short : ms.length<32) :
    value (pack ms) v=ms.countP (fun m=>m.testBit v) := by
  induction ms with
  | nil => simp [pack,value,val5]
  | cons m ms ih =>
    have hlen : ms.length+1<32 := short
    rw [pack,value_add,ih (by omega),List.countP_cons]
    have room := List.countP_le_length (p:=fun (m : ℕ)=>m.testBit v) (l:=ms)
    cases e : m.testBit v <;> simp only [Bool.toNat_false,Bool.toNat_true,
      Bool.false_eq_true,true_implies,if_true,if_false,Nat.add_zero] <;> apply Nat.mod_eq_of_lt <;> omega

def exceeds (twentyFour : Bool) (p : Planes) : ℕ :=
  if twentyFour then p.e &&& p.d &&& (p.c ||| p.b ||| p.a)
  else p.e &&& (p.d ||| p.c)

private theorem cut : ∀ a b c d e flag : Bool,
    (if flag then ((e && d) && ((c || b) || a)) else (e && (d || c)))=false →
    val5 a b c d e ≤ if flag then 24 else 19 := by decide

theorem within {p : Planes} {flag : Bool} (clear : exceeds flag p=0) (v : ℕ) :
    value p v ≤ if flag then 24 else 19 := by
  have h:=congrArg (fun n : ℕ=>n.testBit v) clear
  apply cut
  cases flag <;> simpa [exceeds] using h

#print axioms read_pack
#print axioms within
end Erdos142OverlapCounter
