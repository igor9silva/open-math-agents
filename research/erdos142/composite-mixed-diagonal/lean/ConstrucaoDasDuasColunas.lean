import FormaDasColoracoesExtremais

/-! Every enumerated pattern actually works. Arbitrary singleton colors
may be placed anywhere in the opposite boundary column. -/
namespace Erdos142CompositeExtremal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142Composite
set_option maxHeartbeats 3200000

theorem core_mem {p c h : ℕ} (hl : 1≤h) (hu : h≤p) :
    c+h*p∈lineSites (c+p) p p := by
  apply mem_image.mpr
  have eq:=congrArg (·*p) (Nat.sub_add_cancel hl)
  simp only [Nat.add_mul,Nat.one_mul] at eq
  exact ⟨h-1,mem_range.mpr (by omega),by omega⟩

theorem outside_unique {p c j x : ℕ} (hp : 3≤p) (box : c∈Icc 1 2)
    (mem : x∈pattern p c j) (diff : x%p≠c) : x=3-c+j*p := by
  rcases mem_insert.mp mem with yes | core
  · exact yes
  · obtain ⟨i,_,rfl⟩:=mem_image.mp core
    have cp : c<p := by obtain ⟨_,_⟩:=mem_Icc.mp box;omega
    exact False.elim (diff (by simp [Nat.add_mod c p,Nat.mod_eq_of_lt cp]))

theorem pattern_card {p c j : ℕ} (hp : 3≤p) (box : c∈Icc 1 2) : (pattern p c j).card=p+1 := by
  unfold pattern
  rw [card_insert_of_notMem,line_card (by omega : 0<p)]
  intro member
  obtain ⟨i,_,eq⟩:=mem_image.mp member
  have cb:=mem_Icc.mp box
  have mod_:=congrArg (·%p) eq
  simp [Nat.add_mod c p,Nat.mod_eq_of_lt (show c<p by omega),
    Nat.mod_eq_of_lt (show 3-c<p by omega)] at mod_
  omega

theorem pattern_fits {p c j : ℕ} (hp : 3≤p) (box : c∈Icc 1 2) (jp : j<p+2) :
    pattern p c j⊆Icc 1 (p*(p+1)+2) := by
  intro x hx;have cb:=mem_Icc.mp box
  rcases mem_insert.mp hx with rfl | m
  · have limit:=Nat.mul_le_mul_right p (show j≤p+1 by omega)
    rw [Nat.mul_comm (p+1) p] at limit;exact mem_Icc.mpr ⟨by omega,by omega⟩
  · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
    have limit:=Nat.mul_le_mul_right p (show i+1≤p by exact mem_range.mp hi)
    rw [Nat.succ_mul] at limit
    rw [Nat.mul_add,Nat.mul_one];exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem pattern_hits {p c j : ℕ} (prime : p.Prime) (hp : 3≤p) (box : c∈Icc 1 2) (jp : j<p+2) :
    hits (p+2) (p*(p+1)+2) (pattern p c j) := by
  rintro ⟨a,d⟩ ⟨apos,dp,end_⟩
  change 1≤a at apos
  change 0<d at dp
  change a+(p+2-1)*d ≤ p*(p+1)+2 at end_
  rw [show p+2-1=p+1 by omega,Nat.succ_mul] at end_
  obtain ⟨cl,cu⟩:=mem_Icc.mp box
  have nval : p*(p+1)=p*p+p := by ring
  have dal : d≤p := by
    by_contra! high
    have growth:=Nat.mul_le_mul_left p (show p+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one] at growth;omega
  by_cases special : d=p
  · have rangeA : a≤2 := by rw [special] at end_;omega
    by_cases same : a=c
    · refine ⟨1,by omega,?_⟩
      change a+1*d∈pattern p c j
      rw [same,special];exact mem_insert_of_mem (core_mem le_rfl (by omega))
    · have opp : a=3-c := by omega
      exact ⟨j,jp,by change a+j*d∈pattern p c j;rw [opp,special];exact mem_insert_self ..⟩
  let inst : NeZero p:=⟨prime.ne_zero⟩
  let z:ZMod p:=((c:ZMod p)-(a+d))*(d:ZMod p)⁻¹
  have cop : d.Coprime p := (Nat.coprime_of_lt_prime dp.ne' (by omega : d<p) prime).symm
  have ident : z*d+((a+d:ℕ):ZMod p)=c := by
    dsimp only [z];push_cast
    rw [mul_assoc,mul_comm (d:ZMod p)⁻¹,ZMod.coe_mul_inv_eq_one d cop,mul_one,sub_add_cancel]
  let i:=z.val+1
  let y:=a+i*d
  have zl:=z.val_lt
  have iy : 1 ≤ i ∧ i ≤ p := by dsimp only [i];omega
  have same : y%p=c%p := (ZMod.natCast_eq_natCast_iff ..).mp (by
    change ((a+(z.val+1)*d:ℕ):ZMod p)=(c:ZMod p)
    push_cast;rw [ZMod.natCast_zmod_val];push_cast at ident;linear_combination ident)
  let h:=row p y
  have after:=Nat.mul_le_mul_right d iy.1
  have before:=Nat.mul_le_mul_right d iy.2
  rw [Nat.one_mul] at after
  have y1 : 1≤y := by dsimp [y];omega
  have form:=index_in_column prime.pos cl (by omega) y1 same
  change y=h*p+c at form
  by_cases first : h=0
  · rw [first,Nat.zero_mul,Nat.zero_add] at form
    have data : a=1 ∧ d=1 ∧ c=2 := by dsimp only [y] at form;omega
    refine ⟨p+1,by omega,?_⟩
    change a+(p+1)*d∈pattern p c j
    rw [data.1,data.2.1,Nat.mul_one,show 1+(p+1)=c+1*p by omega]
    exact mem_insert_of_mem (core_mem le_rfl (by omega))
  by_cases core : h≤p
  · refine ⟨i,by omega,?_⟩
    change y∈pattern p c j
    rw [form,Nat.add_comm];exact mem_insert_of_mem (core_mem (by omega) core)
  · have big:=Nat.mul_le_mul_right p (show p+1≤h by omega)
    rw [Nat.succ_mul] at big
    have one : d=1 := by dsimp only [y] at form;omega
    have point : a=c+p*p := by
      rw [one,Nat.mul_one] at before end_
      dsimp only [y] at form
      rw [one,Nat.mul_one] at form
      omega
    refine ⟨0,by omega,?_⟩
    change a+0*d∈pattern p c j
    rw [Nat.zero_mul,Nat.add_zero,point];exact mem_insert_of_mem (core_mem (by omega) le_rfl)

#print axioms pattern_hits
#print axioms pattern_card
end Erdos142CompositeExtremal
