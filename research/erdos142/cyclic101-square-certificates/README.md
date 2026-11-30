# Square concentration and a twelve-point recognition lemma modulo 101

Let $Q$ be the 50 nonzero squares and $H$ the 25 nonzero fourth powers in the field of 101 elements. Call a set free if it contains no four terms $a,a+d,a+2d,a+3d$ with nonzero $d$. For a fixed $Q$, precisely **150** free sets have both at least 31 points and at least 22 points in $Q$. Each has size 31 and contains exactly 22 squares. They form three orbits under multiplication by nonzero squares. [The three representatives and witnesses](results.json) · [Earlier profile and two exhaustive searches](https://github.com/igor9silva/open-math-agents/tree/9cd6aef32bfc44f639bfd51b4b8a45c2d6ba5654/research/erdos142/cyclic101-quadratic-concentration)

## An unconditional theorem in Lean

The twelve residues {1, 5, 36, 52, 56, 78, 79, 80, 84, 87, 88, 95} are all fourth powers. There is exactly one free subset of the field of size at least 31 containing them. The full set of 31 residues is given in the data. The twelve inclusions are the only membership conditions in the theorem. The proof checks a 6,748-leaf certificate in the Lean kernel. Its declarations were independently replayed with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [The recognition theorem](lean/CincoNucleosQuadraticosK1279737.lean) · [The finite certificate](lean/CincoNucleosQuadraticosK1279737P00.lean) · [All 31 residues](results.json)

## Exact maximum with 25 squares

A free set containing at least 25 nonzero squares has at most **29 points**. An explicit set meets this bound. The theorem `CotaQ25.maximum` quantifies over every subset of the field. The ordinary Lean kernel checked the witness, all 3,056 normalized starting words and their 9,212 terminal cases, and the coverage argument joining them. The value 29 was reported in the earlier computational profile. This proof removes the need to assume that a separate program ran the search correctly. [Exact maximum](lean/MaximoCom25Quadrados.lean) · [A 29-point witness](lean/ExemploDosQuadrados25.lean)

## Many peaks in the 31-point case

At each centre $t$, split the points of a 31-element set $A$ according to whether $t-a$ is a nonzero square or a nonsquare. Call the larger of those two counts the peak. If all peaks are at most 18, at least **58 centres** have peak 18, including at least **27 centres outside $A$**. In fact, writing $D$ for the centres with peak 18 gives $4|D|+|D\cap A|\ge261$. The proof sums a pointwise upper bound for the squared difference of the two counts and applies the quadratic-character second-moment identity. The condition on the peaks is a hypothesis. The lemma applies to any 31-point set, independently of progressions. [Peak theorem](lean/CentrosDePicoDezoito101.lean) · [Second-moment identity](lean/EnergiaDosCentros101.lean)

## Finite certificates for the profile

| Minimum points in $Q$ | Maximum total size | Normalized starting words | Certificate leaves |
| ---: | ---: | ---: | ---: |
| 22 | 31 | 49,834 | 9,519,704 |
| 23 | 30 | 16,700 | 782,922 |
| 24 | 30 | 16,700 | 209,721 |
| 25 | 29 | 3,056 | 9,212 |

The certificate for 22 squares closes 6,735,931 leaves by a square count, 2,783,768 by a whole-field count, and five by a forced explicit solution. The independent reader constructs the three square-dilation orbits, verifies their 150 distinct members are free, and checks that adding any site to any member creates a four-term progression. This makes a terminal solution a proof of uniqueness on its search branch. [Independent certificate reader](CheckSquareCertificates.cpp)

To obtain the starting words, split $Q=H\mathbin{\dot\cup}4H$. One part contains at least half the required squares. Multiplication by a square puts that part into $H$. Rotation by powers of 16 then puts its 25-bit membership word in least numerical order. The reader enumerates every possible word from scratch and discards words containing a progression in $H$. On a branching step it verifies both possibilities for the chosen site. For an exclusion leaf, each omitted site must be absent or complete a progression with three forced sites. Any two candidates sharing a color must complete a progression with two forced sites. At most one site of each color can be used. [Search program](producer.cpp) · [Normalization in Lean](lean/ConverteCotasQuadraticas.lean)

The three numerical maxima and the 150 placements agree with the earlier profile. This supplement adds independently verifiable certificates, the explicit recognition theorem and a Lean reader for the exclusion data. The ordinary Lean kernel proves that a complete collection of accepted exclusions implies the corresponding upper bound. Executing that reader on an entire stream and replaying every concrete exclusion in the ordinary kernel are separate checks. The executable accepted every branch and the coverage test at thresholds 23, 24 and 25. For threshold 22 it accepted all 49,829 residual starts and 9,517,355 leaves. The ordinary kernel separately replays each of the five exceptional words. It proves that the three orbits contain precisely 150 distinct free sets with 31 points and 22 nonzero squares. The classification theorem identifies every qualifying set with an orbit member given the residual coverage certificate. The residual certificate itself currently has executable validation. [Three orbits](lean/TresOrbitasDeQuadrados101.lean) · [Classification and its remaining hypothesis](lean/ClassificaVinteEDoisQuadrados.lean) The ordinary kernel has also replayed the entire 25-square row. The 23- and 24-square rows still have a gap between executable validation and complete ordinary kernel replay. [Coverage theorem](lean/CoberturaDeQuadradosExecutavel.lean) · [Reduction for the five exceptional words](lean/CoberturaDosVinteEDoisQuadrados.lean)

For a hypothetical free set of exactly 32 points, the checked classification has a further consequence. In every affine coordinate system its overlap with the nonzero squares lies between 10 and 21, with lower bound 11 when zero is absent. The upper bound follows because every qualifying set with overlap at least 22 has size 31. The lower bound follows by applying that upper bound to the nonsquares and accounting for zero. The theorem takes the same residual coverage hypothesis. [Affine range theorem](lean/BarreiraDosQuadradosPara32.lean)

## Reproduction

Use Python 3.10 or later and a C++17 compiler that supports unsigned 128-bit integers. On a Unix-like system the following command generates each tree and streams it to a separate verifier. The verifier enumerates its own starting words and reconstructs every path. To retain the bytes, add `--keep` followed by the path of a new directory.

    python3 reproduce.py 25 24 23 22

For the 12-point theorem use a built checkout of formal-conjectures at the revision below with Lean 4.33.1. For a square threshold, replace the endpoint option with `--search 25`, `--search 24`, `--search 23` or `--search 22`. At 22 the Lean reader covers all starting words outside the five explicitly listed ones. To replay the five regular kernel proofs, the orbit count and the theorem joining them with residual coverage, use the endpoint shown below. The independent C++ reader covers all five explicit words and the residual words. [Pinned environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source hashes](modules.tsv)

    python3 verify_lean.py /path/to/formal-conjectures --endpoint MaximoCom25Quadrados
    python3 verify_lean.py /path/to/formal-conjectures --endpoint CentrosDePicoDezoito101
    python3 verify_lean.py /path/to/formal-conjectures --endpoint CincoNucleosQuadraticosK1279737
    python3 verify_lean.py /path/to/formal-conjectures --search 25 --lanes 3
    python3 verify_lean.py /path/to/formal-conjectures --endpoint BarreiraDosQuadradosPara32

The classification endpoint uses the sixteen previously certified eleven-point templates. The verifier regenerates their 92 large certificate modules from the included C++ and Python sources and checks their recorded SHA-256 digests. Endpoints that do not need those templates skip regeneration. [Template construction](https://github.com/igor9silva/open-math-agents/tree/c198434f09e8ca4868a23409aef24ba529bb0144/research/erdos142/recognizing-large-sets-mod-101)

The finite cyclic question and the asymptotic interval question have different scopes. All the bounds above concern the fixed field of 101 elements. Historical priority for the recognition lemma remains undetermined. [Finite problem P2622](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)
