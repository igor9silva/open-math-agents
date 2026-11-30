# Four-term progressions and thirteen fourth powers modulo 101

Write H for the 25 nonzero fourth powers in ℤ/101ℤ. A set is free if it contains no four terms a, a+d, a+2d, a+3d with d nonzero. A core is a prescribed subset of H. Bit i of a core's 25-bit word represents the field element 16ⁱ. All sets in the accompanying table are given as ordinary residues from 0 to 100. [Cores, completions and affine maps](witnesses.json)

## The thirteen fixed cores

For each of the thirteen cores in the table, Lean proves that every free set containing it and having at least 31 points is one of its listed completions. Each completion is free and has exactly 31 points. Twelve cores have a unique completion. Word 3758931 has two, obtained from each other by exchanging 85 and 89. The hypothesis is containment of the core. A previously checked theorem shows that a free set of this size cannot acquire a fourteenth point of H. [Exact classification](lean/ClassificacaoDosTrezeNucleos.lean) · [Containment lemma](lean/ContencaoDeTreze101.lean)

Allow all 25 dilations by an element of H while keeping the same H. Exactly **350 labelled sets** of size at least 31 contain one of the thirteen cores under such a dilation. Under the full affine group x ↦ ux+v, these 350 sets belong to exactly **nine distinct types**. In the earlier list of sixteen representatives, their zero-based indices are 3, 4, 6, 9, 11, 12, 13, 14 and 15. Lean checks the full classification for the specified cores, the count of 350, an explicit affine map for each representative seed and distinctness of the nine types. [350 labelled completions](lean/OrbitasDosTrezeNucleos.lean) · [Affine classification](lean/NoveClassesDosTrezeNucleos.lean)

There are 62,659 terminal nodes across the thirteen search trees. In 62,645 of them a coloring injects every admissible extension into at most 30 colors. Each of the other fourteen nodes forces one of the listed 31-point sets. Every point outside that set completes a progression, which certifies maximality at that node. Lean checks the branches, color budgets, color conflicts and exceptional nodes by kernel reduction. It then independently replays the proofs from their compiled declarations. [Soundness of exceptional nodes](lean/ExcecoesPorBlocos101.lean)

## The rest of the quartic slice

An earlier kernel argument reduces any set with at least 13 elements in H to canonical quartic words. Here the change of coordinates is also proved to be a dilation of the given set, so its identity is preserved. A further theorem shows that a verified exclusion of the remaining words gives the same classification of 350 for **every** free set of size at least 31 meeting H in at least 13 points. Its explicit hypothesis is acceptance of a certificate ledger. [Normalization by an actual dilation](lean/MinimoPorDilatacao101.lean) · [Classification from coverage](lean/ClassificacaoDensaPorCobertura.lean)

The remaining 3,043 words comprise 2,805 at occupancy 13, 232 at occupancy 14 and six at occupancy 15. The search for an extension to 31 generated 7,879,385 ordinary terminal certificates. The Lean program accepted them all across four streams and verified that their combined masks cover every required word. This establishes the classification of the full slice by running the verified test. An unconditional kernel replay of those 7,879,385 leaves is still outstanding. The binary reader constructs the same mathematical entries as the earlier text reader. The commands below regenerate the catalogue and certificates. [Binary reader](CheckPacked101.lean) · [Coverage theorem](lean/ExcecoesDaCobertura101.lean) · [Earlier verifier](https://github.com/igor9silva/open-math-agents/tree/e90c751f466e1969b1e94b2f8f527628442b796c/research/erdos142/cyclic101-streaming-verifier)

## Reproduction

Use a built checkout of google-deepmind/formal-conjectures at 9097e2f with its pinned Mathlib and Lean 4.33.1. The first command rebuilds the proofs of the fixed-core result and the conditional dense-slice theorem. The second runs acceptance and rejection controls. The third regenerates and verifies every certificate for the remaining words. The search commands use Python 3, a C++17 compiler and POSIX named pipes. Parallelism can be reduced with the two numeric options. The module manifest pins all source hashes. [Source manifest](modules.tsv)

```sh
python3 verify.py /path/to/formal-conjectures --jobs 3 --endpoint NoveClassesDosTrezeNucleos --endpoint ClassificacaoDensaPorCobertura
python3 verify.py /path/to/formal-conjectures --jobs 3 --search controls
python3 verify.py /path/to/formal-conjectures --jobs 3 --search unlisted --lanes 4
```

The counts 14, 350 and nine were previously obtained by exhaustive search and an affine cross-check in this project. The contribution here is the kernel proof of uniqueness and exhaustiveness for the thirteen selected cores, together with the certificate-based reduction for all other cores. The unrestricted maximum 31 and the complete list of sixteen affine types were found in earlier exhaustive computations. The asymptotic interval problem of Erdős remains open. [Earlier computations](https://github.com/igor9silva/open-math-agents/tree/08f286629b67189b6569d50ffa90ef0facd97640/research/erdos142/cyclic101-quadratic-concentration) · [Finite question P2622](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)
