import ClassificacaoFinitaDaDiagonal
import ContagemDasDuasColunas

/-! The eleven exceptional transversals at p=7 and the single one at
p=13 are checked directly against every progression. Each also avoids
a specific progression finishing at the next site. -/
namespace Erdos142OptimizerSearch
open Finset Erdos142MissingSites Erdos142CompositeExtremal
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

def allMet (k n : ℕ) (ls : List ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range (n-(k-1)*(i+1))).all fun j =>
      (List.range k).any (fun h => ls.contains (j+1+h*(i+1)))

theorem allMet_sound {k n : ℕ} {ls : List ℕ} (hk : 1<k) (ok : allMet k n ls=true) :
    hits k n ls.toFinset := by
  rintro ⟨a,d⟩ ⟨a1,dp,end_⟩
  change 1≤a at a1
  change 0<d at dp
  change a+(k-1)*d≤n at end_
  have step:=Nat.le_mul_of_pos_left d (show 0<k-1 by omega)
  have first:=List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel dp] at first
  have second:=List.all_eq_true.mp first (a-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel a1] at second
  obtain ⟨i,ik,m⟩:=List.any_eq_true.mp second
  exact ⟨i,List.mem_range.mp ik,List.mem_toFinset.mpr (List.contains_iff_mem.mp m)⟩

def missedAtEnd (p : ℕ) (ls : List ℕ) : Bool :=
  (List.range p).any fun j =>
    let d:=j+1
    let a:=lastLength p+1-(p+1)*d
    decide (1≤a) && (List.range (p+2)).all (fun i => !(ls.contains (a+i*d)))

def LastMiss (p : ℕ) (H : Finset ℕ) : Prop :=
  ∃ a d,1≤a ∧ 0<d ∧ a+(p+1)*d=lastLength p+1 ∧ ∀ i,i<p+2 → a+i*d∉H

theorem missedAtEnd_sound {p : ℕ} {ls : List ℕ} (ok : missedAtEnd p ls=true) :
    LastMiss p ls.toFinset := by
  obtain ⟨j,_,yes⟩:=List.any_eq_true.mp ok
  let a:=lastLength p+1-(p+1)*(j+1)
  change (decide (1≤a) && _)=true at yes
  obtain ⟨lo,steps⟩:=Bool.and_eq_true_iff.mp yes
  have apos:=of_decide_eq_true lo
  refine ⟨a,j+1,apos,by omega,by dsimp only [a] at *;omega,?_⟩
  intro i hi inside
  have nope:=List.all_eq_true.mp steps i (List.mem_range.mpr hi)
  have yes:=List.contains_iff_mem.mpr (List.mem_toFinset.mp inside)
  change (!(ls.contains (a+i*(j+1))))=true at nope
  rw [yes] at nope
  contradiction

abbrev Audit (p : ℕ) (ls : List ℕ) : Prop :=
  ls.toFinset⊆Icc 1 (lastLength p) ∧ ls.toFinset.card=p+1 ∧ 3∉ls.toFinset ∧
  allMet (p+2) (lastLength p) ls=true ∧ missedAtEnd p ls=true

private theorem audit7 : extraSeven.all (fun l => decide (Audit 7 l))=true := by decide +kernel
private theorem audit13 : extraThirteen.all (fun l => decide (Audit 13 l))=true := by decide +kernel

def Good (p : ℕ) (H : Finset ℕ) : Prop :=
  H⊆Icc 1 (lastLength p) ∧ H.card=p+1 ∧ 3∉H ∧ hits (p+2) (lastLength p) H ∧ LastMiss p H

theorem audited {p : ℕ} {ls : List ℕ} (ok : Audit p ls) : Good p ls.toFinset :=
  ⟨ok.1,ok.2.1,ok.2.2.1,allMet_sound (by omega) ok.2.2.2.1,missedAtEnd_sound ok.2.2.2.2⟩

theorem regular_form {p : ℕ} {ls : List ℕ} (mem : ls∈regular p) :
    ∃ c∈Icc 1 2,∃ j,j<p+2 ∧ ls=template p c j := by
  obtain ⟨c,cols,chosen⟩:=List.mem_flatMap.mp mem
  obtain ⟨j,js,eq⟩:=List.mem_map.mp chosen
  exact ⟨c,mem_Icc.mpr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at cols;omega),
    j,List.mem_range.mp js,eq.symm⟩

theorem regular_good {p c j : ℕ} (prime : p.Prime) (hp : 5≤p) (box : c∈Icc 1 2) (jp : j<p+2) :
    Good p (pattern p c j) := by
  have cb:=mem_Icc.mp box
  have away (i : ℕ) : 3+i*p∉pattern p c j := by
    intro mem
    rcases mem_insert.mp mem with eq | core
    · have rem:=congrArg (·%p) eq
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show 3<p by omega),
        Nat.mod_eq_of_lt (show 3-c<p by omega)] at rem;omega
    · obtain ⟨h,_,eq⟩:=mem_image.mp core
      have rem:=congrArg (·%p) eq
      simp [Nat.add_mod c p,Nat.mod_eq_of_lt (show c<p by omega),Nat.mod_eq_of_lt (show 3<p by omega)] at rem
      omega
  exact ⟨pattern_fits (by omega) box jp,pattern_card (by omega) box,by simpa using away 0,
    pattern_hits prime (by omega) box jp,3,p,by decide,prime.pos,by dsimp [lastLength];ring,fun i _ => away i⟩

theorem listed_good {p : ℕ} (prime : p.Prime) (hp : 5≤p) {ls : List ℕ} (mem : ls∈known p) :
    Good p ls.toFinset := by
  rcases List.mem_append.mp mem with reg | rest
  · obtain ⟨c,cb,j,jp,rfl⟩:=regular_form reg
    rw [template_finset]
    exact regular_good prime hp cb jp
  by_cases seven : p=7
  · subst p
    have e : ls∈extraSeven := by simpa using rest
    exact audited (of_decide_eq_true (List.all_eq_true.mp audit7 ls e))
  by_cases thirteen : p=13
  · subst p
    have e : ls∈extraThirteen := by simpa using rest
    exact audited (of_decide_eq_true (List.all_eq_true.mp audit13 ls e))
  simp [seven,thirteen] at rest

#print axioms listed_good
end Erdos142OptimizerSearch
