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

Nine normalized sets already arise from the sixteen published affine representatives. The data give the original representative, the change of coordinates, the residues and a translated fourth-power class with 12 or 13 marked points for each of the nine. The count of nine refers here to placements from the known representatives. The exhaustive run over all starting words tests whether there are further placements. [Known placements and affine witnesses](known-placements.json) · [Previously computed representatives](https://github.com/igor9silva/open-math-agents/blob/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101/Representantes101.lean)

## Reproduction

With the built Lean 4.33.1 environment at the revision below, this command compiles the included source closure and independently replays each module in the ordinary kernel. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source digests](modules.tsv)

    python3 verify.py /path/to/formal-conjectures --endpoint TresQuartosSaturados101 --jobs 2

To regenerate and exhaust all starting words, use Python 3.10 or later and a C++17 compiler with unsigned 128-bit integer support. The output directory stores validated intermediate counts so that the same run can resume.

    python3 run_three_quarters.py . results --jobs 2

This normalization is a reduction for a finite question in the field of order 101. Its historical priority is undetermined. [Finite problem P2622](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)
