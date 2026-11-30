import ContaSequenciasDeReparo

/-! All cardinality-q transversals of the length-p windows in [0,qp+t),
with arbitrary forbidden residue classes. -/
namespace Erdos142WindowTiling
open Finset
set_option maxHeartbeats 1600000

def Hits (p n : ℕ) (H : Finset ℕ) := ∀ s,s+p ≤ n → ∃ y∈H,s ≤ y ∧ y < s+p
def layout (p q : ℕ) (u : Fin q→ℕ) := (univ : Finset (Fin q)).image (fun i => i.val*p+u i)
def eligible (p t : ℕ) (F : Finset ℕ) := (Ico t p) \ F

private theorem read_row {i h p : ℕ} (small : h < p) : (i*p+h)/p=i := by
  apply Nat.div_eq_of_lt_le (by omega)
  rw [Nat.add_mul,Nat.one_mul];omega

theorem card_layout {p q : ℕ} {u : Fin q→ℕ} (small : ∀ i,u i < p) : (layout p q u).card=q := by
  rw [layout,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j eq
  apply Fin.ext
  have rows:=congrArg (fun y => y/p) eq
  change (i.val*p+u i)/p=(j.val*p+u j)/p at rows
  simpa only [read_row (small i),read_row (small j)] using rows

theorem layout_unique {p q : ℕ} {u v : Fin q→ℕ} (ub : ∀ i,u i < p) (vb : ∀ i,v i < p)
    (same : layout p q u=layout p q v) : u=v := by
  funext i
  have mem : i.val*p+u i∈layout p q v := same ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,eq⟩:=mem_image.mp mem
  have rows:=congrArg (fun y => y/p) eq
  change (j.val*p+v j)/p=(i.val*p+u i)/p at rows
  rw [read_row (vb j),read_row (ub i)] at rows
  obtain rfl:=Fin.ext rows
  exact (Nat.add_left_cancel eq).symm

theorem forced_layout {p q t : ℕ} {H : Finset ℕ} (hits : Hits p (q*p+t) H)
    (card : H.card=q) : ∃ u:Fin q→ℕ,(∀ i,u i < p) ∧ H=layout p q u := by
  classical
  have block (i : Fin q) : ∃ y∈H,i.val*p ≤ y ∧ y < i.val*p+p := by
    apply hits
    have next:=Nat.mul_le_mul_right p (show i.val+1 ≤ q by omega)
    rw [Nat.add_mul,Nat.one_mul] at next
    omega
  let y (i : Fin q) := Classical.choose (block i)
  let u (i : Fin q) := y i-i.val*p
  have valid (i : Fin q) : y i∈H ∧ i.val*p ≤ y i ∧ y i < i.val*p+p := Classical.choose_spec (block i)
  have bound (i : Fin q) : u i < p := by have := valid i;dsimp [u];omega
  have subset : layout p q u⊆H := by
    intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    have v:=valid i
    have eq : i.val*p+u i=y i := by dsimp [u];omega
    exact eq.symm ▸ v.1
  exact ⟨u,bound,(eq_of_subset_of_card_le subset (by rw [card_layout bound,card])).symm⟩

private theorem mono_of_next {q : ℕ} (u : Fin q→ℕ)
    (next : ∀ i j:Fin q,i.val+1=j.val → u j ≤ u i) : Antitone u := by
  cases q with
  | zero => intro i; exact Fin.elim0 i
  | succ q => exact Fin.antitone_iff_succ_le.mpr (fun i => next i.castSucc i.succ rfl)

theorem layout_hits_iff {p q t : ℕ} (tp : t < p) (u : Fin q→ℕ) (bound : ∀ i,u i < p) :
    Hits p (q*p+t) (layout p q u) ↔ Antitone u ∧ ∀ i,t ≤ u i := by
  have tile {i j : Fin q} (ij : i.val < j.val) : i.val*p+u i < j.val*p := by
    have n:=Nat.mul_le_mul_right p (show i.val+1 ≤ j.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at n
    have := bound i
    omega
  constructor
  · intro hits
    have anti : Antitone u := by
      apply mono_of_next
      intro i j ij
      by_contra! up
      let s:=i.val*p+u i+1
      have ib:=bound i
      have jb:=bound j
      have cap:=Nat.mul_le_mul_right p (show j.val+1 ≤ q by omega)
      rw [Nat.add_mul,Nat.one_mul] at cap
      have jump : j.val*p=i.val*p+p := by rw [←ij,Nat.add_mul,Nat.one_mul]
      obtain ⟨y,hy,lo,hi⟩:=hits s (by dsimp [s];omega)
      obtain ⟨k,_,rfl⟩:=mem_image.mp hy
      dsimp only [s] at lo hi
      by_cases earlier : k.val ≤ i.val
      · rcases earlier.lt_or_eq with lt|eq
        · have := tile lt;omega
        · obtain rfl:=Fin.ext eq;omega
      · have kj : j.val ≤ k.val := by omega
        rcases kj.lt_or_eq with lt|eq
        · have := tile lt;omega
        · obtain rfl:=Fin.ext eq;omega
    refine ⟨anti,?_⟩
    intro i
    have occupied := i.isLt
    let j : Fin q := ⟨q-1,by omega⟩
    have jlast : j.val+1=q := by dsimp [j];omega
    have end_ : q*p=j.val*p+p := by conv_lhs => rw [←jlast,Nat.add_mul,Nat.one_mul]
    have order := anti (show i ≤ j by change i.val ≤ q-1;omega)
    by_contra! bad
    obtain ⟨y,hy,lo,_⟩:=hits (j.val*p+u j+1) (by omega)
    obtain ⟨k,_,rfl⟩:=mem_image.mp hy
    rcases lt_or_eq_of_le (show k.val ≤ j.val by omega) with lt|eq
    · have := tile lt;omega
    · obtain rfl:=Fin.ext eq;omega
  · rintro ⟨anti,tail⟩ s fit
    let k:=s/p
    let r:=s%p
    have qr : k*p+r=s := by simpa only [k,r,Nat.mul_comm] using Nat.div_add_mod s p
    have rp : r < p := Nat.mod_lt _ (by omega)
    have kq : k < q := by
      by_contra! beyond
      have := Nat.mul_le_mul_right p beyond
      omega
    let i : Fin q:=⟨k,kq⟩
    have bi:=bound i
    have ti:=tail i
    have point (j : Fin q) : j.val*p+u j∈layout p q u := mem_image_of_mem _ (mem_univ j)
    by_cases before : r ≤ u i
    · exact ⟨_,point i,by change s ≤ k*p+u i;omega,by change k*p+u i < s+p;omega⟩
    · have next : k+1 < q := by
        by_contra! last
        have end_ : q*p=k*p+p := by rw [show q=k+1 by omega,Nat.add_mul,Nat.one_mul]
        omega
      let j : Fin q:=⟨k+1,next⟩
      have step : u j ≤ u i := anti (show i ≤ j by exact Nat.le_succ _)
      have jump : j.val*p=k*p+p := by change (k+1)*p=_;rw [Nat.add_mul,Nat.one_mul]
      exact ⟨_,point j,by rw [jump];omega,by rw [jump];omega⟩

/-- The budget q forces one hole per whole tile. Every valid offset stays
in the allowed tail and offsets decrease weakly from tile to tile. -/
theorem classify {p q t : ℕ} (tp : t < p) (F H : Finset ℕ) :
    (Hits p (q*p+t) H ∧ H.card=q ∧ ∀ y∈H,y%p∉F) ↔
    ∃ u:Fin q→ℕ, Antitone u ∧ (∀ i,u i∈eligible p t F) ∧ H=layout p q u := by
  constructor
  · rintro ⟨hits,card,legal⟩
    obtain ⟨u,bound,rfl⟩:=forced_layout hits card
    obtain ⟨weak,tail⟩:=(layout_hits_iff tp u bound).mp hits
    refine ⟨u,weak,fun i => mem_sdiff.mpr ⟨mem_Ico.mpr ⟨tail i,bound i⟩,?_⟩,rfl⟩
    have h:=legal (i.val*p+u i) (mem_image_of_mem _ (mem_univ i))
    simpa only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt (bound i)] using h
  · rintro ⟨u,weak,legal,rfl⟩
    have ends_ (i : Fin q) := mem_Ico.mp (mem_sdiff.mp (legal i)).1
    have bound (i : Fin q) := (ends_ i).2
    refine ⟨(layout_hits_iff tp u bound).mpr ⟨weak,fun i => (ends_ i).1⟩,card_layout bound,?_⟩
    intro y hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    simpa only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt (bound i)] using (mem_sdiff.mp (legal i)).2

#print axioms classify
end Erdos142WindowTiling
