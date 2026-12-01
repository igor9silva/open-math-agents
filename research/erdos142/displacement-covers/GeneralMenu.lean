import FinitePacking
import GeneralTiles
import MenuScales
import StepMenus

/-! Any finite menu that can realize each displacement separately gives a
uniform construction from a single four-progression-free difference basis. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns ParallelTriples.Comparison ParallelTriples.TwoRows

private theorem carry_rows {C : Finset ℕ} {a h d b c s : ℕ}
    (ha : a ∈ C) (hh : a+h ∈ C) (dir : d=b*h+c ∨ b*h=d+c) :
    ∃ x, row (piece C b s c) s x ∧ row (piece C b s c) s (x+d) := by
  obtain ⟨ra, rac⟩ := piece_rows ha b s c
  obtain ⟨rb, rbc⟩ := piece_rows hh b s c
  rw [Nat.mul_add] at rb rbc
  rcases dir with eq|eq
  · exact ⟨b*a, ra, by convert rbc using 1; omega⟩
  · exact ⟨b*a+c, rac, by convert rb using 1; omega⟩

private theorem translate_row {B D : Finset ℕ} {t s x : ℕ} (inc : ∀ j ∈ D,t+j ∈ B)
    (r : row D s x) : row B s (t+x) :=
  ⟨inc _ r.1, by simpa [Nat.add_assoc] using inc _ r.2.1,
    by simpa [Nat.add_assoc] using inc _ r.2.2⟩

theorem menu_from_basis {S C : Finset ℕ} {M H W : ℕ} (good : legal S)
    (steps : ∀ s ∈ S, s ≤ M) (safe : Free C) (short : ∀ j ∈ C, j ≤ W)
    (diffs : ∀ h ≤ H, ∃ a ∈ C, a+h ∈ C) :
    let m := 4*(M+1)
    let k := Fintype.card (TileIndex m)
    ∃ B : Finset ℕ, Free B ∧ B.card ≤ k*(C.card*6) ∧
      (∀ j ∈ B, j ≤ 3^k*(8*m*W+(3*m+2*M)+1)) ∧
      ∀ d : ℕ, d+1 ≤ H → ∃ s ∈ S, ∃ x, row B s x ∧ row B s (x+d) := by
  classical
  let m := 4*(M+1)
  have pick (c : ℕ) : ∃ s ∈ S, 0<s ∧ Free (six s c) := by
    rcases Nat.eq_zero_or_pos c with rfl|p
    · obtain ⟨s, hs, sp, _⟩ := good 1 (by decide)
      exact ⟨s, hs, sp, (local_criterion sp).mpr (by unfold resonant; omega)⟩
    · exact good c p
  choose s member positive adm using pick
  let f (i : TileIndex m) := piece C (stride m i) (s i.1.val) i.1.val
  have free_f (i : TileIndex m) : Free (f i) :=
    piece_free (stride_carry (steps _ (member i.1.val)) i) safe (adm _)
  have cap (i : TileIndex m) : (f i).card ≤ C.card*6 := piece_size _ _ _ _
  have wid (i : TileIndex m) (j : ℕ) (hj : j ∈ f i) : j ≤ 8*m*W+(3*m+2*M) := by
    have piece_bound := piece_width short hj
    have strideW := Nat.mul_le_mul_right W (stride_bound m i)
    have c := i.1.isLt
    have sc := steps _ (member i.1.val)
    omega
  obtain ⟨B, safeB, small, width, copies⟩ := finite_packing f free_f cap wid
  refine ⟨B, safeB, small, width, ?_⟩
  intro d hd
  obtain ⟨i, h, hh, dir⟩ := two_scales d m (by dsimp [m]; omega)
  obtain ⟨a, ha, hah⟩ := diffs h (hh.trans hd)
  obtain ⟨x, hit, hit'⟩ := carry_rows (s := s i.1.val) ha hah dir
  obtain ⟨t, inc⟩ := copies i
  exact ⟨s _, member _, t+x, translate_row inc hit,
    by simpa [Nat.add_assoc] using translate_row inc hit'⟩

#print axioms menu_from_basis
end ParallelTriples.Menus
