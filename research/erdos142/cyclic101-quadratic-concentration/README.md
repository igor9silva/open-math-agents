# Quadratic concentration of four-progression-free sets modulo 101

Let Q be the 50 nonzero squares in the field of 101 elements and let H be the 25 nonzero fourth powers. An admissible set A contains no four terms a, a+d, a+2d, a+3d with d nonzero. How large can A be if a specified number of its points lie in Q? Translation and multiplication by a nonzero field element transport the conclusions to every affine image of Q. The finite problem is related to the interval problem through cyclic digit sets. [Finite problem P2622](https://www.theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)

## Concentration profile

| Required points in Q | Admissible seed classes of exactly that size in Q | Maximum total size of A | Classes attaining that maximum |
| ---: | ---: | ---: | ---: |
| 22 | 7,171,432 | 31 | 3 |
| 23 | 429,518 | 30 | 86 |
| 24 | 12,342 | 30 | 5 |
| 25 | 124 | 29 | 5 |
| 26 | 0 | No admissible set | 0 |

Both class columns use multiplication by nonzero squares, which preserves the distinguished Q. The last column counts full sets of the indicated maximum size with **at least** the required occupancy. In particular, every admissible 31-set meets each affine image of Q in at most 22 points. Equality occurs in just three square-dilation classes for a fixed Q. They belong to two full affine classes, numbered 6 and 12 in the zero-based list of sixteen previously computed representatives. The three complete sets and the other extremal representatives are included in the data. The 23-, 24- and 25-point thresholds each give the same number of full affine classes as square-dilation classes within that row. [Explicit representatives](profile.json) · [Earlier classification](https://github.com/igor9silva/open-math-agents/tree/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101)

For example, {0,1,2,4,5,14,16,17,20,22,30,47,52,54,62,68,70,71,76,77,79,80,81,84,85,87,96,97,98} has 29 points and contains 25 nonzero squares. Lean verifies attainment in each of the first four rows. The upper endpoints in the table have two exhaustive computer checks. Replaying all the exclusions behind these endpoints in the Lean kernel remains open. [Kernel-checked witnesses](lean/TestemunhasDosResiduos.lean) · [29-point example](lean/ExemploDosQuadrados25.lean)

## What the Lean kernel proves

* Every hypothetical 40-point admissible set has an affine copy meeting Q in at least 23 points and H in at least 12 points. A 42-point set would give at least 24 in Q and 12 in H. The argument takes the second moment of the occupancies of two disjoint 50-point sets, the squares and nonsquares. Multiplying by 4 interchanges the two fourth-power cosets inside Q. [Density reduction](lean/MetadeDensaModulo101.lean) · [Second-moment identity](lean/JanelasSegundoMomento.lean)
* The largest admissible subset of H has **exactly 15 points**. All 15-point possibilities, after multiplication by a fourth power, contain one of the six explicit 15-point cores. The local sets then equal their core. Each core is admissible, and their 150 rotations have distinct binary labels. The 25 coordinates are in the order 16⁰,…,16²⁴. Fifty four-term progressions within H already force the result. Packed Boolean truth tables test all 2²⁵ assignments in 32 pieces. The proof establishes how the bit positions represent actual subsets and how each listed edge maps to a progression in the field. [Exact maximum in H](lean/TestemunhasDosResiduos.lean) · [Six-core theorem](lean/SeisFormasDoQuarto.lean) · [Admissibility and distinctness](lean/SeisRepresentantesDistintos.lean)
* The earlier published unconditional global upper bound is 42. The two earlier full searches give the exact unrestricted maximum 31. The results on Q and H add structure to that finite value and provide a different approach to formalizing the outstanding gap. [Global bound in the kernel](https://github.com/igor9silva/open-math-agents/blob/2d610129f283e3c6cbf0c72b9f4370192891dbf9/research/erdos142/cyclic101-gram-and-windows/lean/LimiteGlobalDeQuarentaDois.lean)

## How the upper bounds are checked

### Extremal extensions of the fourth powers

Fix the 25 nonzero fourth powers H. Among all admissible sets containing at least 15 points of H, the **maximum total size is 30**. There are **exactly 25 maximizers**, all dilates of

    {1,3,16,20,24,25,27,34,36,37,55,59,60,61,64,65,66,68,71,75,78,79,84,88,89,92,95,97,99,100}

by elements of H. Only one of the six local 15-point cores supports size 30. The other five each have maximum extension size 29. The Lean proof checks a proper coloring on every ordinary leaf of six branching certificates. A separate tree for the exceptional core isolates the unique 30-point extension in those coordinates. The 25 rotations are distinct and exhaustive. Consequently a four-progression-free set of size at least 31 meets each affine image of H in at most 14 points. [Exact capacities and uniform bound](lean/QuinzeQuartasPotencias.lean) · [Exceptional extension](lean/UnicaExtensaoDeTrinta.lean) · [Classification for fixed H](lean/TodasAsTrintaComQuinze.lean)

Allow the distinguished template to vary over all affine images of H. Then **exactly 10,100 labelled admissible sets** have size at least 30 and meet one such template in at least 15 points. They form a single affine orbit. For each member the template with overlap at least 15 is unique, and every other affine fourth-power template has overlap at most 12. The proof uses the nonzero centered moments of orders two and three to distinguish the 10,100 affine images, and checks 101 translations in each of four slope classes for the overlap assertion. [Full affine classification and count](lean/TodasAsCopiasAfins.lean) · [Unique distinguished template](lean/ClassificacaoAfimDosTrinta.lean)

Here is also the **exhaustive computation** for the preceding two thresholds. A core is a locally admissible subset of H, of exactly the indicated size, up to multiplication by H. Its capacity is the largest admissible superset anywhere in the field. Extra points of H are allowed.

| Points in a core | Cores of capacity 29 | Cores of capacity 30 | Cores of capacity 31 |
| ---: | ---: | ---: | ---: |
| 13 | 861 | 1,944 | 13 |
| 14 | 126 | 106 | 0 |
| 15 | 5 | 1 | 0 |

Thus the sharp maximum overlap of a 31-point admissible set with an affine copy of H is **13**. Lean checks an example attaining 13. The exclusion at 14 in this sharper statement uses exhaustive computation. The 13 normalized cores in the first row give 14 full 31-point extensions. One core, word 3758931, admits two. Each root has 25 distinct rotations because 13 is coprime to 25. This gives 350 labelled 31-sets with 13 points in the specified H. A separate check through all affine copies of the sixteen known 31-point representatives reproduced those fourteen normalized sets exactly. Nine of the sixteen full affine classes attain overlap 13. [Explicit Lean example](lean/ExemploDoQuartoTreze.lean) · [Numerical data and representative masks](quarter_profile.json) · [Direct search and affine cross-check](verify_quarters.py)

To reproduce the three rows, run the command below. Passing `--atlas-only` checks the overlap spectrum of the sixteen representatives. The table of starting words for the global search has a separate kernel proof of completeness at thresholds 10 and 12. It checks the full space of 25-bit assignments in 128 pages. [Catalogue inclusion theorems](lean/TodasAsPalavrasMinimas.lean)

    python3 verify_quarters.py 15 14 13

### Extensions of the squares

For a fixed q, choose any q-point subset S of A∩Q. Split Q as H and −H. Exchanging the two halves ensures that at least half of S is in H. Multiplication by 16 rotates its 25 coordinates. Enumerating all locally admissible masks and choosing a minimum among their rotations covers every possibility for S∩H. For even q, both choices of the larger side can represent balanced seeds. The direct enumeration performs the extra orbit comparison before counting classes.

The direct program generates the 5,050 progressions from field arithmetic, then intersects their constraints with the two halves of Q. It enumerates the second half by an increasing subset search. For each completed seed, a progression with three points already in the seed excludes its fourth point. A second exact subset search on the remaining sites finds the largest extension, including possible extra points in Q. A final search collects every extremal extension up to the square multipliers. [Direct enumeration](audit_half.cpp)

The second program starts from rotation orbits found by an independent 25-bit scan. It builds a compatibility graph for the remaining vertices. A proper graph coloring bounds how many more vertices can be chosen, and including a new point updates the incompatible pairs. At q=22 only 27 completed seeds required another search after coloring to exclude size 32. At q=23 the corresponding number was 16 to exclude size 31. The coloring bound sufficed immediately on all completed 24- and 25-seeds. The two programs agree on the histogram of single-point extension bounds for every q. [Rotation enumeration](necklaces.cpp) · [Coloring search](color_extensions.cpp)

## A third exhaustive search for the unrestricted maximum

Any admissible 32-set would have an affine copy with at least 19 points in Q and at least 10 in H. Record its exact intersection with H by the binary digits at 1,16,…,16²⁴ modulo 101. Multiplying by an element of H preserves both occupancies and rotates these digits. Lean proves that the set can be chosen with the smallest word among its 25 rotations. The proof also identifies the set represented by the word with the actual intersection. [Kernel-checked normalization](lean/PalavraCanonicaDoQuarto.lean)

The search generates all admissible words on H and takes one word from each rotation orbit. The initial counts at sizes 10 through 15 are 47,907, 33,134, 13,644, 2,818, 232 and 6. Sites in H outside the chosen word are excluded. A search for the remaining points first meets the quota in Q, then the global quota. It bounds extensions by proper colorings of the compatibility graph and updates that graph after each choice. All **97,741 orbits** were exhausted in **560,084,324 recursive calls**, excluding size 32. Combined with the 31-point witness, this recovers the exact finite maximum by a third route. The 40-point test takes 164,411 calls. The normalization and explicit witnesses have been replayed in the Lean kernel. The full exclusion at size 32 uses the C++ enumeration. [Driver](global_search.cpp) · [Counts by target and quarter size](global_counts.json) · [Earlier two global searches](https://github.com/igor9silva/open-math-agents/tree/df5f4c11a00459779dc2e36e48d087523d12578d/research/erdos142/independent-31-enumerations)

The following command rebuilds the enumeration, regenerates the initial words, and searches for an unrestricted 32-set. As a positive control it also recovers a 31-set with a prescribed quarter intersection and checks it against every progression. Select 40 or 42 for a shorter run.

    python3 verify_global.py 32 --jobs 3

## Reproduction and sources

Use a C++17 compiler supporting unsigned 128-bit integers and Python 3.8 or later. The default command rebuilds both programs, reruns every row, checks all reported witnesses directly against the progressions, and recomputes affine equivalence. Individual rows can be selected, for example with 24 25 26. For the Lean proofs use Lean 4.33.1 and the pinned formal-conjectures environment. [Pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

    python3 verify_search.py
    python3 verify.py /path/to/formal-conjectures --jobs 3

Halbeisen and Halbeisen study avoidance of progressions in cyclic groups. Eyidoğan, Göral and Kutlu count progressions in the full set of squares, including zero, in finite fields. The finite profile above concerns the largest progression-free extensions under a prescribed occupancy of the nonzero squares. We did not locate this profile or the six-core classification in the sources checked. Historical priority remains undetermined. [Halbeisen and Halbeisen, 2005](https://doi.org/10.4171/EM/16) · [Eyidoğan, Göral and Kutlu, 2023](https://doi.org/10.1016/j.ffa.2023.102264)
