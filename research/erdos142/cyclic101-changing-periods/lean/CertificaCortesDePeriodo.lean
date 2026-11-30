import RotacoesCiclicas

/-! A bounded deletion search for ordinary digit sets in [0,100].
Outside vertices and cyclic progressions give verifiable obstructions.
Soundness needs no assumption about how an obstruction is chosen. -/
namespace Erdos142CutCertificate
open Finset Erdos142CyclicWords Erdos142Periodic Erdos142Transfer
set_option maxHeartbeats 2400000

def terms (m a d : ℕ) : List ℕ := [a%m,(a+d)%m,(a+2*d)%m,(a+3*d)%m]

def Good (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ,a<m → 0<d → d<m → ∃x∈terms m a d,x∉S

theorem good_of_cyclic {m : ℕ} {S : Finset ℕ} (cyc : CyclicFree 4 m (Lift (S : Set ℕ))) :
    Good m S := by
  intro a d ha hd hm
  by_contra! no
  apply cyc
  refine ⟨a,d,by positivity,by exact_mod_cast ha,by exact_mod_cast hd,by exact_mod_cast hm,?_⟩
  intro j hj hi
  lift j to ℕ using hj
  have limit : j<4 := by exact_mod_cast hi
  have member : (a+j*d)%m∈S := no _ (by interval_cases j <;> simp [terms])
  exact ⟨_,member,by norm_cast⟩

inductive Reason where
  | outside (x : ℕ)
  | run (a d : ℕ)

def Reason.sites (m : ℕ) : Reason → List ℕ
  | .outside x => [x]
  | .run a d => terms m a d

def Reason.valid (m : ℕ) : Reason → Bool
  | .outside x => decide (m≤x)
  | .run a d => decide (a<m ∧ 0<d ∧ d<m)

private theorem misses {m : ℕ} {S : Finset ℕ} (fit : S⊆range m) (g : Good m S)
    {o : Reason} (ok : o.valid m=true) : ∃x∈o.sites m,x∉S := by
  cases o with
  | outside x =>
    have h : m≤x := of_decide_eq_true ok
    exact ⟨x,by simp [Reason.sites],fun inS => (Nat.not_lt_of_ge h) (mem_range.mp (fit inS))⟩
  | run a d =>
    have h : a<m ∧ 0<d ∧ d<m := of_decide_eq_true ok
    exact g a d h.1 h.2.1 h.2.2

def clear (w x : ℕ) := w ^^^ 2^x

private theorem clear_digits {w x : ℕ} (on_ : w.testBit x=true) :
    digits 101 (clear w x) = (digits 101 w).erase x := by
  ext i
  by_cases same : i=x
  · subst i
    simp [digits,clear,Nat.testBit_xor,Nat.testBit_two_pow,on_]
  · simp [digits,clear,Nat.testBit_xor,Nat.testBit_two_pow,same,Ne.symm same]

def node (m : ℕ) (known : List ℕ) (pick : ℕ → Option Reason) (w : ℕ)
    (last : Bool) (child : ℕ → Bool) : Bool :=
  if w.testBit 0 then (last && decide (w∈known)) ||
    (match pick w with
     | none => false
     | some o => o.valid m && (o.sites m).all (fun x => decide (x<101) && w.testBit x && child x))
  else true

def check (m : ℕ) (known : List ℕ) (pick : ℕ → Option Reason) : ℕ → ℕ → Bool
  | 0,w => node m known pick w true (fun _ => true)
  | b+1,w => node m known pick w false (fun x => check m known pick b (clear w x))

private theorem read_node {m w : ℕ} {known : List ℕ} {pick : ℕ → Option Reason}
    {last : Bool} {child : ℕ → Bool} {S : Finset ℕ} (sub : S⊆digits 101 w)
    (anchor : 0∈S) (fit : S⊆range m) (good : Good m S)
    (ok : node m known pick w last child=true) :
    (last=true ∧ w∈known) ∨ ∃x,x∈digits 101 w ∧ x∉S ∧ child x=true := by
  have z : w.testBit 0=true := (mem_filter.mp (sub anchor)).2
  simp only [node,z,if_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with yes|next
  · exact Or.inl yes
  right
  cases e : pick w with
  | none => simp [e] at next
  | some o =>
    simp only [e,Bool.and_eq_true,List.all_eq_true] at next
    obtain ⟨x,hx,missing⟩ := misses fit good next.1
    have bits := next.2 x hx
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr (of_decide_eq_true bits.1.1),bits.1.2⟩,missing,bits.2⟩

private theorem erase_contains {S D : Finset ℕ} (sub : S⊆D) {x : ℕ} (away : x∉S) :
    S⊆D.erase x := by
  intro y hy
  exact mem_erase.mpr ⟨fun eq => away (eq ▸ hy),sub hy⟩

theorem sound (m : ℕ) (known : List ℕ) (pick : ℕ → Option Reason) (b w : ℕ)
    (S : Finset ℕ) (sub : S⊆digits 101 w) (anchor : 0∈S) (fit : S⊆range m)
    (good : Good m S) (budget : (digits 101 w).card ≤ S.card+b)
    (ok : check m known pick b w=true) : ∃v∈known,S=digits 101 v := by
  induction b generalizing w with
  | zero =>
    rcases read_node sub anchor fit good ok with leaf|⟨x,hx,away,_⟩
    · exact ⟨w,leaf.2,eq_of_subset_of_card_le sub (by omega)⟩
    · have h := card_le_card (erase_contains sub away)
      rw [card_erase_of_mem hx] at h
      have pos := card_pos.mpr ⟨x,hx⟩
      omega
  | succ b ih =>
    rcases read_node sub anchor fit good ok with leaf|⟨x,hx,away,next⟩
    · exact False.elim (Bool.noConfusion leaf.1)
    · have eq := clear_digits ((mem_filter.mp hx).2)
      apply ih (clear w x) (eq.symm ▸ erase_contains sub away) _ next
      rw [eq,card_erase_of_mem hx]
      omega

private def seek (m w : ℕ) : ℕ → ℕ → Option Reason
  | 0,_ => none
  | fuel+1,d =>
    let runs := starts m w d
    if runs=0 then seek m w fuel (d+1) else some (.run runs.log2 d)

def choose (m w : ℕ) : Option Reason :=
  if w >>> m != 0 then some (.outside w.log2) else seek m w (m/2) 1

#print axioms sound
#print axioms good_of_cyclic
end Erdos142CutCertificate
