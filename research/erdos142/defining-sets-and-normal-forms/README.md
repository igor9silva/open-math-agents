# Defining sets and affine representatives for four-term progressions modulo 101

Let a set in ℤ/101ℤ be free when it contains no progression a, a+d, a+2d, a+3d with d nonzero. Let F consist of all affine images of sixteen specified free sets of size 31. Earlier Lean proofs establish that F has 161,600 distinct members. The indices below start at zero. [The sixteen representatives and their affine orbits](https://github.com/igor9silva/open-math-agents/tree/ff812761ee608502c48de205c3c042721da1e1df/research/erdos142/optimal-31-mod-101)

## How many prescribed residues determine a set?

For each of the two representatives in the table, eight is the smallest number of prescribed members that distinguish it from every other member of F. Lean checks the lower and upper bounds separately. The lower bound also applies when every free set of size at least 31 is allowed.

| Representative | Eight prescribed residues |
|---|---|
| 5 | 12, 37, 39, 41, 50, 59, 66, 70 |
| 7 | 0, 2, 15, 21, 30, 40, 47, 73 |

For representative 5, four one-point exchanges force 12, 39, 41 and 50 to be prescribed. For representative 7, they force 2, 15, 47 and 73. After those four choices, a seven-element prescription includes three further points. There are 2,925 triples among the 27 remaining points of each representative. Just 30 explicit alternative sets cover every triple in the first case and 19 cover every triple in the second. Each alternative has 31 points, is free and differs from the target. The upper bound checks all affine images in F against the eight prescribed residues. [Witnesses and affine maps](defining_sets.json) · [Representative 5](lean/OitoMarcasNaClasse05.lean) · [Representative 7](lean/OitoMarcasNaClasse07.lean)

The two affine orbits contain 20,200 distinct sets. Lean proves that every one of them has defining number eight within F. In particular, seven prescribed residues from any of these targets admit another free 31-set. An independent Python check counts all eight-point defining subsets within F. There are 316 choices for representative 5 and 137 for representative 7. [Theorem for both orbits](lean/OitoMarcasEmDuasOrbitas.lean) · [Independent count](check_defining_sets.py)

For unrestricted completions of size at least 31, Lean certifies a defining number between eight and eleven for every target in those two orbits. The eleven prescribed residues for representative 5 are 4, 7, 12, 22, 37, 39, 41, 50, 59, 60 and 70. For representative 7 they are 0, 1, 2, 15, 29, 30, 47, 53, 56, 65 and 73. Checking those roots took 27,977 and 57,883 leaves. [Unrestricted bounds](lean/EntreOitoEOnzeMarcas.lean) · [Class 5 search](lean/OnzePositivosK5.lean) · [Class 7 search](lean/OnzePositivosK7.lean)

A separate unrestricted search allows all 93 other residues at its root and seeks every free completion of size at least 31. Each prescription has one completion in this computation. The two search trees have 11,809,125 ordinary leaves and two exceptional leaves in total. At an ordinary leaf a coloring by at most 30 colors bounds the size. At an exceptional leaf the 31 prescribed points already form a saturated set. The Python audit checks the trees independently, including every split, every coloring and saturation. Replaying all 11,809,127 leaves in the Lean kernel is a remaining step. [Producer](producer.cpp) · [Independent geometric check](audit_positive.py)

## One orientation per affine class

Let Q and H be the nonzero squares and fourth powers, respectively. Among the affine images of A, first maximize the number of points in Q, and then the number in H. Break ties by minimizing the binary word of H-membership in the order 1, 16, 16², …, 16²⁴, then the binary word of the entire set in ordinary residue order. Lean proves that each orbit has exactly one such representative. For any free 31-set, that representative has at least 18 points in Q and at least 9 in H. For a 32-set the corresponding thresholds are 19 and 10. The square count never exceeds twice the quartic count in the chosen orientation. These inequalities also yield exclusions when an affine image of the already prescribed points exceeds the available occupancy. [Normalization](lean/RepresentanteAfimDeMaiorIntersecao.lean) · [Exclusions from a partial set](lean/CortePorSubconjuntoTransladado101.lean)

Lean verifies a table of all sixteen canonical representatives of F. Their square counts range from 20 to 22, and their quartic counts at that maximum range from 11 to 13. They use thirteen distinct quartic words and sixteen distinct full words. Each table entry includes the original class index, an affine map and the 31 residues in canonical coordinates. The theorem `full_coverage_iff` expresses the remaining unrestricted classification as a search for a canonical free 31-set whose full word is outside this explicit table. Coverage of that unrestricted search remains open in the Lean development. [Table](canonical.json) · [Recognition theorem](lean/CodigosCanonicosDasDezesseis.lean)

## Reproduction

Use Lean 4.33.1 and a built copy of google-deepmind/formal-conjectures at the pinned revision used by the parent project. The verifier rebuilds the source modules in a fresh directory and replays their declarations. Its manifest records the SHA-256 of each source. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Manifest](modules.tsv)

```sh
python3 verify.py /path/to/formal-conjectures --jobs 2
python3 canonical_forms.py representatives.json canonical-reproduced.json
python3 check_defining_sets.py
python3 verify_eight.py
```

The second command independently enumerates affine maps in two ways. The third checks all listed alternatives and counts the eight-point defining subsets. The last command requires Python 3.10 or later and a C++17 compiler supporting 128-bit integers, such as GCC or Clang. It regenerates both unrestricted trees and audits them in batches. Allow about 2 GiB of temporary storage for the search file.

To check one portion of the unrestricted eight-clue proof in Lean, retain the raw search file and select a segment. Class 5 has 669 segments numbered 0–668 and class 7 has 907 numbered 0–906. The index records the digest of the entire search file and the starting assumptions of each segment. To emit a whole proof for either class, replace `--part 0` with `--all` and use the final theorem name printed by the generator. [Index](kernel_index.json) · [Lean proof generator](make_kernel_bundle.py)

```sh
python3 verify_eight.py --keep-trees trees.jsonl
python3 make_kernel_bundle.py trees.jsonl part-5-0 5 --part 0
python3 part-5-0/verify.py /path/to/formal-conjectures --endpoint OitoIrrestritosC05K0P00
```

The finite cyclic problem supplies progression-free digit sets for interval constructions related to Erdős #142. This supplement adds defining-set proofs and a verified recognition test to the sixteen previously exhibited classes. The asymptotic question and the unrestricted Lean classification remain open. Halbeisen and Halbeisen studied the cyclic extremal function. TheoremDB's earlier literature audit found no value for the order-101, four-term case in their tables. [Halbeisen and Halbeisen](https://doi.org/10.4171/EM/16) · [TheoremDB literature audit](https://theoremdb.org/records/z101-four-ap-free-attempt-literature-audit-and-exact-plan/) · [Erdős #142](https://www.erdosproblems.com/142)
