import AusenciasEmOrdem

/-! The Landman–Robertson–Culver construction, with a stride coprime
to every possible positive common difference. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142Composite Erdos142MixedPlateau
set_option maxHeartbeats 1600000

def regularSites (s m c : ℕ) := (Icc 1 (c-1)).image (fun h => m+h*s)

theorem regular_mem {s m c i : ℕ} (one : 0 < i) (ic : i < c) : m+i*s∈regularSites s m c :=
  mem_image.mpr ⟨i,mem_Icc.mpr ⟨one,by omega⟩,rfl⟩

/-- The regular column hits each eligible coprime progression
individually. Other steps fitting in the same ambient interval may be
handled separately at a penultimate mixed threshold. -/
theorem regular_step {s m c a d : ℕ} (m2 : 2 ≤ m) (ms : m ≤ s)
    (a1 : 1 ≤ a) (dp : 0 < d) (ap : a+(s+m-1)*d ≤ c*s+2*m-1)
    (dc : d < c) (cop : d.Coprime s) :
    ∃ i,i < s+m ∧ a+i*d∈regularSites s m c := by
  let n:=c*s+2*m-1
  change a+(s+m-1)*d ≤ n at ap
  have sp : 0 < s := by omega
  let inst : NeZero s:=⟨sp.ne'⟩
  let z:ZMod s:=((m:ZMod s)-a)*(d:ZMod s)⁻¹
  have ident : z*d+(a:ZMod s)=m := by
    dsimp only [z]
    rw [mul_assoc,mul_comm (d:ZMod s)⁻¹,ZMod.coe_mul_inv_eq_one d cop,mul_one,sub_add_cancel]
  let i:=z.val
  let x:=a+i*d
  have ismall : i < s := z.val_lt
  have same : x%s=m%s := (ZMod.natCast_eq_natCast_iff ..).mp (by
    change ((a+z.val*d:ℕ):ZMod s)=(m:ZMod s)
    push_cast;rw [ZMod.natCast_zmod_val];linear_combination ident)
  let h:=row s x
  have x1 : 1 ≤ x := by dsimp [x];omega
  have form:=index_in_column sp (show 1 ≤ m by omega) ms x1 same
  change x=h*s+m at form
  have after:=Nat.mul_le_mul_right d (show i+m ≤ s+m-1 by omega)
  rw [Nat.add_mul] at after
  have room:=Nat.le_mul_of_pos_right m dp
  have hc : h < c := by
    by_contra! high
    have top:=Nat.mul_le_mul_right s high
    dsimp only [x,n] at form ap;omega
  by_cases zero : h=0
  · rw [zero,Nat.zero_mul,Nat.zero_add] at form
    have before:=Nat.le_mul_of_pos_right i dp
    change a+i*d=m at form
    refine ⟨i+s,by omega,?_⟩
    rw [Nat.add_mul,←Nat.add_assoc,form,Nat.mul_comm s d]
    exact regular_mem dp dc
  · refine ⟨i,by omega,?_⟩
    change x∈regularSites s m c
    rw [form,Nat.add_comm]
    exact regular_mem (by omega) hc

theorem regular_valid_for_steps {s m c : ℕ} (m2 : 2 ≤ m) (ms : m ≤ s) (c3 : 3 ≤ c)
    (units : ∀ d,0 < d → d < c → 1+(s+m-1)*d ≤ c*s+2*m-1 → d.Coprime s) :
    let n:=c*s+2*m-1
    regularSites s m c⊆Icc 1 n ∧ (regularSites s m c).card=c-1 ∧ hits (s+m) n (regularSites s m c) := by
  let n:=c*s+2*m-1
  have sp : 0 < s := by omega
  refine ⟨?_,?_,?_⟩
  · intro x h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    have num:=Nat.mul_le_mul_right s ((mem_Icc.mp hi).2.trans (Nat.sub_le c 1))
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · unfold regularSites
    rw [card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
    intro i _ j _ same
    exact Nat.eq_of_mul_eq_mul_right sp (Nat.add_left_cancel same)
  rintro ⟨a,d⟩ ⟨a1,dp,ap⟩
  change 1 ≤ a at a1
  change 0 < d at dp
  change a+(s+m-1)*d ≤ n at ap
  have dc : d < c := by
    by_contra! big
    have edge:=Nat.mul_le_mul_left (s+m-1) big
    have count : c*s+(m-1)*c=(s+m-1)*c := by
      rw [show s+m-1=s+(m-1) by omega,Nat.add_mul,Nat.mul_comm s c]
    rw [←count] at edge
    have price:=Nat.mul_le_mul_left (m-1) c3
    dsimp only [n] at ap;omega
  exact regular_step m2 ms a1 dp ap dc (units d dp dc (by change _ ≤ n;omega))

theorem regular_valid {s m c : ℕ} (m2 : 2 ≤ m) (ms : m ≤ s) (c3 : 3 ≤ c)
    (units : ∀ d,0 < d → d < c → d.Coprime s) :
    let n:=c*s+2*m-1
    regularSites s m c⊆Icc 1 n ∧ (regularSites s m c).card=c-1 ∧ hits (s+m) n (regularSites s m c) :=
  regular_valid_for_steps m2 ms c3 (fun d dp dc _ => units d dp dc)

theorem regular_lower {s m c : ℕ} (m2 : 2 ≤ m) (ms : m ≤ s) (c3 : 3 ≤ c)
    (units : ∀ d,0 < d → d < c → d.Coprime s) : c*s+2*m ≤ w₂ (s+m) c := by
  obtain ⟨fit,card,hit⟩:=regular_valid m2 ms c3 units
  have lo:=mixed_gt_of_hit (by omega : 1 < s+m) fit hit (by omega : (regularSites s m c).card < c)
  omega

#print axioms regular_valid
#print axioms regular_lower
end Erdos142OrderedSites
