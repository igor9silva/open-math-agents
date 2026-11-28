import Blocos147

/-!
# A two-copy test for using the 60-digit seed in arbitrary rows

For this particular seed every bad spacing has a four-term arithmetic
progression in the union of just two consecutive copies. The row indices
{0,1} therefore witness failure of the universal independent-row property.
The finite negative certificates give a start and a positive step.
-/

namespace Erdos142Two

open Erdos142Blocks

def adjacentRows : Set ℤ := {i | i = 0 ∨ i = 1}

private theorem adjacent_free : Free adjacentRows := by
  intro a ha b hb c hc d hd h
  change a = 0 ∨ a = 1 at ha
  change b = 0 ∨ b = 1 at hb
  change c = 0 ∨ c = 1 at hc
  change d = 0 ∨ d = 1 at hd
  obtain ⟨e,f⟩ := h
  omega

def Universal (q : ℕ) (D : Set ℤ) : Prop :=
  ∀ A : Set ℤ, Free A → ∀ F : ℤ → Set ℤ,
    (∀ i ∈ A, F i ⊆ D) → (∀ i ∈ A, Free (F i)) → Free (Stack (q:ℤ) A F)

def TwoCopies (q : ℕ) := Stack (q:ℤ) adjacentRows (fun _ => Seed)

private abbrev inCopies (q x : ℤ) : Prop := x ∈ seedDigits ∨ x-q ∈ seedDigits

private theorem mem_of_inCopies {q : ℕ} {x : ℤ} (h : inCopies (q:ℤ) x) :
    x ∈ TwoCopies q := by
  rcases h with ha | hb
  · exact ⟨0, Or.inl rfl, x, ha, by ring⟩
  · exact ⟨1, Or.inr rfl, x-q, hb, by ring⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def witness : ℕ → ℤ × ℤ
  | 1 => (1, 1)
  | 2 => (1, 1)
  | 3 => (1, 1)
  | 4 => (5, 1)
  | 5 => (10, 1)
  | 6 => (6, 1)
  | 7 => (6, 1)
  | 8 => (6, 1)
  | 9 => (19, 1)
  | 10 => (10, 1)
  | 11 => (10, 1)
  | 12 => (17, 1)
  | 13 => (14, 1)
  | 14 => (20, 1)
  | 15 => (40, 1)
  | 16 => (21, 1)
  | 17 => (17, 1)
  | 18 => (19, 1)
  | 19 => (20, 1)
  | 20 => (25, 1)
  | 21 => (21, 1)
  | 22 => (21, 1)
  | 23 => (21, 1)
  | 24 => (25, 1)
  | 25 => (25, 1)
  | 26 => (25, 1)
  | 27 => (32, 1)
  | 28 => (28, 1)
  | 29 => (30, 1)
  | 30 => (31, 1)
  | 31 => (36, 1)
  | 32 => (32, 1)
  | 33 => (32, 1)
  | 34 => (32, 1)
  | 35 => (66, 1)
  | 36 => (36, 1)
  | 37 => (36, 1)
  | 38 => (39, 1)
  | 39 => (45, 1)
  | 40 => (60, 1)
  | 41 => (60, 1)
  | 42 => (42, 1)
  | 43 => (48, 1)
  | 44 => (45, 1)
  | 45 => (66, 1)
  | 46 => (66, 1)
  | 47 => (53, 1)
  | 48 => (48, 1)
  | 49 => (69, 1)
  | 50 => (81, 1)
  | 51 => (56, 1)
  | 52 => (53, 1)
  | 53 => (73, 1)
  | 54 => (64, 1)
  | 55 => (60, 1)
  | 56 => (56, 1)
  | 57 => (58, 1)
  | 58 => (64, 1)
  | 59 => (64, 1)
  | 60 => (60, 1)
  | 61 => (60, 1)
  | 62 => (63, 1)
  | 63 => (64, 1)
  | 64 => (64, 1)
  | 65 => (66, 1)
  | 66 => (66, 1)
  | 67 => (66, 1)
  | 68 => (73, 1)
  | 69 => (69, 1)
  | 70 => (75, 1)
  | 71 => (72, 1)
  | 72 => (73, 1)
  | 73 => (73, 1)
  | 74 => (75, 1)
  | 75 => (75, 1)
  | 76 => (75, 1)
  | 77 => (78, 1)
  | 78 => (78, 1)
  | 79 => (80, 1)
  | 80 => (85, 1)
  | 81 => (81, 1)
  | 82 => (81, 1)
  | 83 => (81, 1)
  | 84 => (90, 1)
  | 85 => (85, 1)
  | 86 => (111, 1)
  | 87 => (107, 1)
  | 88 => (93, 1)
  | 89 => (90, 1)
  | 90 => (136, 1)
  | 91 => (111, 1)
  | 92 => (98, 1)
  | 93 => (93, 1)
  | 94 => (115, 1)
  | 95 => (105, 1)
  | 96 => (101, 1)
  | 97 => (98, 1)
  | 98 => (104, 1)
  | 99 => (105, 1)
  | 100 => (110, 1)
  | 101 => (101, 1)
  | 102 => (107, 1)
  | 103 => (104, 1)
  | 104 => (105, 1)
  | 105 => (136, 1)
  | 106 => (111, 1)
  | 107 => (107, 1)
  | 108 => (107, 1)
  | 109 => (110, 1)
  | 110 => (115, 1)
  | 111 => (111, 1)
  | 112 => (111, 1)
  | 113 => (111, 1)
  | 114 => (115, 1)
  | 115 => (115, 1)
  | 116 => (115, 1)
  | 117 => (123, 1)
  | 118 => (118, 1)
  | 119 => (125, 1)
  | 120 => (139, 1)
  | 121 => (126, 1)
  | 122 => (123, 1)
  | 123 => (124, 1)
  | 124 => (125, 1)
  | 125 => (130, 1)
  | 126 => (126, 1)
  | 127 => (126, 1)
  | 128 => (126, 1)
  | 129 => (126, 2)
  | 130 => (130, 1)
  | 131 => (130, 1)
  | 132 => (133, 1)
  | 133 => (134, 1)
  | 134 => (139, 1)
  | 135 => (136, 1)
  | 136 => (136, 1)
  | 137 => (136, 1)
  | 138 => (139, 1)
  | 139 => (139, 1)
  | 140 => (139, 1)
  | 141 => (136, 4)
  | 142 => (142, 1)
  | 143 => (142, 1)
  | 144 => (142, 1)
  | 145 => (140, 2)
  | 146 => (136, 4)
  | 147 => (147, 1)
  | 148 => (139, 4)
  | 149 => (139, 4)
  | 150 => (139, 4)
  | 151 => (137, 5)
  | 152 => (131, 8)
  | 153 => (140, 7)
  | 154 => (131, 8)
  | 155 => (127, 10)
  | 156 => (127, 10)
  | 157 => (116, 14)
  | 158 => (111, 16)
  | 159 => (112, 16)
  | 160 => (147, 15)
  | 161 => (115, 16)
  | 162 => (115, 16)
  | 163 => (113, 17)
  | 164 => (128, 19)
  | 165 => (107, 20)
  | 166 => (107, 20)
  | 167 => (126, 21)
  | 168 => (147, 23)
  | 169 => (116, 27)
  | 170 => (115, 29)
  | 171 => (82, 30)
  | 172 => (83, 30)
  | 173 => (118, 29)
  | 174 => (82, 31)
  | 175 => (85, 31)
  | 176 => (85, 31)
  | 177 => (85, 31)
  | 178 => (83, 32)
  | 179 => (147, 33)
  | 180 => (112, 35)
  | 181 => (112, 35)
  | 182 => (75, 36)
  | 183 => (69, 39)
  | 184 => (69, 39)
  | 185 => (69, 39)
  | 186 => (67, 40)
  | 187 => (147, 41)
  | 188 => (42, 51)
  | 189 => (147, 45)
  | 190 => (144, 53)
  | 191 => (101, 46)
  | 192 => (42, 51)
  | 193 => (42, 51)
  | 194 => (42, 51)
  | 195 => (93, 54)
  | 196 => (142, 55)
  | 197 => (143, 55)
  | 198 => (144, 55)
  | 199 => (93, 54)
  | 200 => (144, 58)
  | 201 => (147, 55)
  | 202 => (26, 59)
  | 203 => (147, 58)
  | 204 => (22, 61)
  | 205 => (143, 63)
  | 206 => (23, 62)
  | 207 => (23, 62)
  | 208 => (23, 62)
  | 209 => (147, 63)
  | 210 => (17, 65)
  | 211 => (17, 65)
  | 212 => (81, 66)
  | 213 => (2, 71)
  | 214 => (147, 68)
  | 215 => (69, 74)
  | 216 => (76, 71)
  | 217 => (3, 72)
  | 218 => (3, 72)
  | 219 => (73, 74)
  | 220 => (73, 74)
  | 221 => (64, 80)
  | 222 => (69, 78)
  | 223 => (64, 80)
  | 224 => (67, 80)
  | 225 => (67, 80)
  | 226 => (67, 80)
  | 227 => (66, 81)
  | 228 => (64, 83)
  | 229 => (48, 94)
  | 230 => (37, 100)
  | 231 => (48, 92)
  | 232 => (48, 95)
  | 233 => (37, 99)
  | 234 => (42, 100)
  | 235 => (42, 98)
  | 236 => (56, 91)
  | 237 => (42, 101)
  | 238 => (48, 99)
  | 239 => (32, 105)
  | 240 => (42, 102)
  | 241 => (42, 100)
  | 242 => (34, 105)
  | 243 => (33, 106)
  | 244 => (48, 99)
  | 245 => (37, 105)
  | 246 => (42, 105)
  | 247 => (36, 106)
  | 248 => (37, 106)
  | 249 => (42, 105)
  | 250 => (42, 105)
  | 251 => (32, 110)
  | 252 => (33, 110)
  | 253 => (34, 110)
  | 254 => (37, 110)
  | 255 => (37, 110)
  | 256 => (37, 110)
  | 257 => (36, 111)
  | 258 => (34, 113)
  | 259 => (33, 114)
  | 260 => (33, 114)
  | 261 => (32, 115)
  | 262 => (26, 121)
  | 263 => (25, 122)
  | 264 => (21, 123)
  | 265 => (23, 124)
  | 266 => (17, 125)
  | 267 => (17, 126)
  | 268 => (23, 124)
  | 269 => (23, 124)
  | 270 => (22, 125)
  | 271 => (22, 125)
  | 272 => (21, 126)
  | 273 => (10, 133)
  | 274 => (11, 133)
  | 275 => (10, 134)
  | 276 => (17, 130)
  | 277 => (8, 135)
  | 278 => (7, 136)
  | 279 => (8, 136)
  | 280 => (11, 136)
  | 281 => (10, 137)
  | 282 => (11, 136)
  | 283 => (8, 139)
  | 284 => (7, 140)
  | 285 => (8, 139)
  | 286 => (6, 141)
  | 287 => (6, 141)
  | 288 => (3, 144)
  | 290 => (2, 145)
  | 292 => (1, 146)
  | _ => (0,0)

private def validRun (q : ℕ) : Bool :=
  let (a,d) := witness q
  decide (0 < d ∧ inCopies (q:ℤ) a ∧ inCopies (q:ℤ) (a+d) ∧
    inCopies (q:ℤ) (a+2*d) ∧ inCopies (q:ℤ) (a+3*d))

private theorem runs : ∀ j : Fin 293, 0 < j.val → j.val ≠ 289 → j.val ≠ 291 →
    validRun j.val = true := by decide +kernel

/-- Testing just two consecutive copies gives an exact characterization for
all positive strides, even when the two translated intervals overlap. -/
theorem two_copies_exact {q : ℕ} (hq : 0 < q) :
    Free (TwoCopies q) ↔ q = 289 ∨ q = 291 ∨ 293 ≤ q := by
  constructor
  · intro hf
    by_contra! wrong
    obtain ⟨ha,hb,small⟩ := wrong
    have c := runs ⟨q,by omega⟩ hq ha hb
    simp only [validRun, decide_eq_true_eq] at c
    obtain ⟨hd,h₀,h₁,h₂,h₃⟩ := c
    have hit := hf _ (mem_of_inCopies h₀) _ (mem_of_inCopies h₁)
      _ (mem_of_inCopies h₂) _ (mem_of_inCopies h₃) (by constructor <;> ring)
    omega
  · intro good
    have hp := (exact_strides hq (Set.Subset.refl Seed) seed_in_palette).2 good
    have hn : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact independent_rows hn ((projection_iff hn _).1 hp) adjacent_free
      (fun _ => Seed) (fun _ _ => Set.Subset.refl Seed) (fun _ _ => seed_free)

/-- For every intermediate palette, arbitrary independent AP-free row
fillings work at q exactly when the single two-copy seed test passes. -/
theorem universal_iff_two_copies {q : ℕ} (hq : 0 < q) {D : Set ℤ}
    (lower : Seed ⊆ D) (upper : D ⊆ Palette) :
    Universal q D ↔ Free (TwoCopies q) := by
  constructor
  · exact fun h => h adjacentRows adjacent_free (fun _ => Seed)
      (fun _ _ => lower) (fun _ _ => seed_free)
  · intro test A hA F hC hF
    have good := (two_copies_exact hq).1 test
    have project := (exact_strides hq lower upper).2 good
    have hn : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact independent_rows hn ((projection_iff hn D).1 project) hA F hC hF

#print axioms two_copies_exact
#print axioms universal_iff_two_copies
end Erdos142Two
