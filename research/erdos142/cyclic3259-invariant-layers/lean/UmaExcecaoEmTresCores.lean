import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Lifting ordered four-point lines into three colours.
Each ordinary fibre omits one colour. An exceptional fibre contains one
specified colour. The conditions below characterize all nonvertical lifts
when the projected lines have distinct sites, are reversible, and avoid the
ordinary support. The vertical assertion uses only the first three terms. -/
namespace ThreeColourException

abbrev C := ZMod 3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def Blocks (A B D E : C → Prop) : Prop :=
  ∀ u e : C, ¬ (A u ∧ B (u+e) ∧ D (u+2*e) ∧ E (u+3*e))

private theorem endpoint_table : ∀ (c b d f : C),
    (∀ u e : C, ¬ (u=c ∧ u+e≠b ∧ u+2*e≠d ∧ u+3*e≠f)) ↔ f=c := by
  decide +kernel

private theorem interior_table : ∀ (c a d f : C),
    (∀ u e : C, ¬ (u≠a ∧ u+e=c ∧ u+2*e≠d ∧ u+3*e≠f)) ↔
      a≠2*c-d ∧ a≠f ∧ 2*c-d≠f := by
  decide +kernel

private theorem vertical_table : ∀ (h u e : C), e≠0 →
    ¬ (u≠h ∧ u+e≠h ∧ u+2*e≠h) := by decide +kernel

private theorem singleton_table : ∀ (c u e : C), e≠0 →
    ¬ (u=c ∧ u+e=c) := by decide +kernel

private theorem reverse_block {A B D E : C → Prop} (h : Blocks A B D E) : Blocks E D B A := by
  rintro u e ⟨h0,h1,h2,h3⟩
  apply h (u+3*e) (-e)
  exact ⟨h3, by simpa only [show (u+3*e)+(-e)=u+2*e by ring] using h2,
    by simpa only [show (u+3*e)+2*(-e)=u+e by ring] using h1,
    by simpa only [show (u+3*e)+3*(-e)=u by ring] using h0⟩

variable {G : Type*} (D : Set G) (hole : G → C) (x : G) (c : C)

def site (r : G) (v : C) : Prop := (r∈D ∧ v≠hole r) ∨ (r=x ∧ v=c)

private theorem ordinary {r : G} (hx : x∉D) (hr : r∈D) (v : C) :
    site D hole x c r v ↔ v≠hole r := by
  have ne : r≠x := fun eq => hx (eq ▸ hr)
  simp [site,hr,ne]

private theorem exceptional (hx : x∉D) (v : C) : site D hole x c x v ↔ v=c := by
  simp [site,hx]

private theorem ordinary_low {r : G} {v : C} (ne : r≠x) (h : site D hole x c r v) : r∈D :=
  h.elim And.left (fun p => (ne p.1).elim)

theorem endpoint {b d f : G} (hx : x∉D) (hb : b∈D) (hd : d∈D) (hf : f∈D) :
    Blocks (site D hole x c x) (site D hole x c b) (site D hole x c d) (site D hole x c f) ↔
      hole f=c := by
  simpa only [Blocks, exceptional D hole x c hx, ordinary D hole x c hx hb,
    ordinary D hole x c hx hd, ordinary D hole x c hx hf] using endpoint_table c (hole b) (hole d) (hole f)

theorem interior {a d f : G} (hx : x∉D) (ha : a∈D) (hd : d∈D) (hf : f∈D) :
    Blocks (site D hole x c a) (site D hole x c x) (site D hole x c d) (site D hole x c f) ↔
      hole a≠2*c-hole d ∧ hole a≠hole f ∧ 2*c-hole d≠hole f := by
  simpa only [Blocks, exceptional D hole x c hx, ordinary D hole x c hx ha,
    ordinary D hole x c hx hd, ordinary D hole x c hx hf] using interior_table c (hole a) (hole d) (hole f)

theorem vertical (hx : x∉D) (r : G) (u e : C) (ne : e≠0) :
    ¬(site D hole x c r u ∧ site D hole x c r (u+e) ∧ site D hole x c r (u+2*e)) := by
  rintro ⟨ha,hb,hd⟩
  by_cases eq : r=x
  · subst r
    exact singleton_table c u e ne ⟨(exceptional D hole x c hx _).mp ha,(exceptional D hole x c hx _).mp hb⟩
  · have hr:=ordinary_low D hole x c eq ha
    exact vertical_table (hole r) u e ne ⟨(ordinary D hole x c hx hr _).mp ha,
      (ordinary D hole x c hx hr _).mp hb,(ordinary D hole x c hx hr _).mp hd⟩

variable (line : G → G → G → G → Prop)

theorem all_lines_iff (hx : x∉D)
    (rev : ∀ {a b d f}, line a b d f → line f d b a)
    (distinct : ∀ {a b d f}, line a b d f → a≠b ∧ a≠d ∧ a≠f ∧ b≠d ∧ b≠f ∧ d≠f)
    (safe : ∀ {a b d f}, line a b d f → a∈D → b∈D → d∈D → f∈D → False) :
    (∀ a b d f, line a b d f →
      Blocks (site D hole x c a) (site D hole x c b) (site D hole x c d) (site D hole x c f)) ↔
    (∀ b d f, line x b d f → b∈D → d∈D → f∈D → hole f=c) ∧
    (∀ a d f, line a x d f → a∈D → d∈D → f∈D →
      hole a≠2*c-hole d ∧ hole a≠hole f ∧ 2*c-hole d≠hole f) := by
  constructor
  · intro all
    exact ⟨fun b d f l hb hd hf => (endpoint D hole x c hx hb hd hf).mp (all x b d f l),
      fun a d f l ha hd hf => (interior D hole x c hx ha hd hf).mp (all a x d f l)⟩
  · rintro ⟨ends,middle⟩ a b d f l u e hit
    obtain ⟨ab,ad,af,bd,bf,df⟩:=distinct l
    obtain ⟨ha,hb,hd,hf⟩:=hit
    by_cases ax : a=x
    · subst a
      have B:=ordinary_low D hole x c ab.symm hb
      have T:=ordinary_low D hole x c ad.symm hd
      have F:=ordinary_low D hole x c af.symm hf
      exact (endpoint D hole x c hx B T F).mpr (ends _ _ _ l B T F) u e ⟨ha,hb,hd,hf⟩
    have A:=ordinary_low D hole x c ax ha
    by_cases bx : b=x
    · subst b
      have T:=ordinary_low D hole x c bd.symm hd
      have F:=ordinary_low D hole x c bf.symm hf
      exact (interior D hole x c hx A T F).mpr (middle _ _ _ l A T F) u e ⟨ha,hb,hd,hf⟩
    have B:=ordinary_low D hole x c bx hb
    by_cases dx : d=x
    · subst d
      have F:=ordinary_low D hole x c df.symm hf
      have back:=(interior D hole x c hx F B A).mpr (middle _ _ _ (rev l) F B A)
      exact reverse_block back u e ⟨ha,hb,hd,hf⟩
    have T:=ordinary_low D hole x c dx hd
    by_cases fx : f=x
    · subst f
      have back:=(endpoint D hole x c hx T B A).mpr (ends _ _ _ (rev l) T B A)
      exact reverse_block back u e ⟨ha,hb,hd,hf⟩
    exact safe l A B T (ordinary_low D hole x c fx hf)

#print axioms all_lines_iff
#print axioms vertical
end ThreeColourException
