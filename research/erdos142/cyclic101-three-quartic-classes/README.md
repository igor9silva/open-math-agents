# Three saturated quartic classes modulo 101

Let $H$ consist of the 25 nonzero fourth powers in the field with 101 elements. The four sets $H,2H,4H,8H$ partition its nonzero elements. For every 31-element set $A$, there is an invertible affine change of coordinates after which one of the following holds.

* $H$ contains at least ten points of $A$.
* Zero lies outside $A$, and $H,2H,4H,8H$ respectively contain **9, 9, 9 and 4** points of $A$.

The theorem has no assumption about arithmetic progressions. If every affine copy of $H$ contains at most nine points, the centre in the second case can avoid any four prescribed positions as well as $A$. There are consequently at least five different possible centres outside $A$. The coordinate change is invertible, so it preserves four-term progressions and affine equivalence. [Formal statements and proofs](lean/TresQuartosSaturados101.lean) · [Affine incidence identities](lean/JanelasSegundoMomento.lean)

## Counting proof

For a nonzero slope $u$ and centre $v$, let $n_i$ be the number of marked points in $v+u2^i H$ and set $d_i=9-n_i$. Summing $d_i d_j$ over all 10,100 choices of $(u,v)$ gives 4,350 for each pair of distinct classes. This follows by counting incidences of one marked point and of two distinct marked points under affine maps. The sum over all six pairs is 26,100.

Suppose every $n_i$ is at most nine. At a centre outside $A$ the four nonnegative deficits sum to five. If at least two are positive, their pairwise products sum to at least four. After discarding any four positions and the 31 points of $A$, there are at least 66 centres left. If every remaining centre had two positive deficits for every slope, the total would be at least $66\cdot100\cdot4=26{,}400$. At some remaining centre the entire deficit therefore lies in one class. Multiplying the slope by a power of two puts this class last.

## Finite search

For a four-term-progression-free set in the second case, multiplication by an element of $H$ rotates its nine marked positions in $H$. Keeping the least rotation leaves 46,185 possible first classes. The search enumerates completions with the prescribed occupancies in the other three classes. It prunes using a colouring of the pairwise compatibility graph and independently checks each reported solution by direct modular arithmetic. The optional cap bounds the overlap with every affine copy of $H$. The default of 25 enumerates the whole normalized slice.

The complete C++ census checked all **46,185** first-class words, visiting **1,690,076,531** search nodes. It found exactly **nine normalized placements**. Undoing multiplication by the 25 elements of $H$ gives **225 labelled sets** with the specified ordered profile at zero. A separate Python audit verified each modular progression and affine witness, expanded all 25 rotations of each placement, and compared that family with a direct scan of all 161,600 placements of the sixteen published representatives. The 225 placements represent six affine classes. Four of the normalized placements have maximum overlap 12 with an affine fourth-power class and five have maximum 13. [Census](census.json) · [Independent audit](census-audit.json) · [Witnesses](known-placements.json) · [Earlier representatives](https://github.com/igor9silva/open-math-agents/blob/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101/Representantes101.lean)

Combining the finite census with the normalization gives a computer-assisted consequence. Every four-term-progression-free set of size 31 in this field has at least ten points in some affine image of $H$. The ordinary Lean kernel checked the normalization, the identification and density of all nine witnesses, and the implication from completeness of this exact rotation-minimal slice to the ten-point conclusion. Exhaustiveness of the concrete C++ search remains the input to that implication. The separate classification search also imposes a minimum of 18 square points in the same coordinates. [Formal implication](lean/CoberturaDoCensoQuartico101.lean) · [Model identifications](lean/NoveRegistrosDeTresQuartos101.lean)

The starting word 238215 has an additional SAT certificate. With its one known placement allowed, the solver returned that set of 31 residues. After excluding that placement, the Lean standard library's executable LRAT checker accepted 49,054 actions for 3,139 clauses. It rejected the same proof for the satisfiable control. The translation from quartic sets to these clauses is supplied as Python source. [Encoder](sat_quartic.py) · [LRAT proof](quartic238215.lrat) · [Receipt](sat-receipt.json)

## Reproduction

With the built Lean 4.33.1 environment at the revision below, this command compiles the included source closure and independently replays each module in the ordinary kernel. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source digests](modules.tsv)

    python3 verify.py /path/to/formal-conjectures --jobs 2

To regenerate and exhaust all starting words, use Python 3.10 or later and a C++17 compiler with unsigned 128-bit integer support. The output directory stores validated intermediate counts so that the same run can resume.

    python3 run_three_quarters.py . results --jobs 2
    python3 audit_census.py census.json
    python3 replay_sat.py --lean /path/to/lean --cadical /path/to/cadical

This normalization is a reduction for a finite question in the field of order 101. Its historical priority is undetermined. [Finite problem P2622](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)
