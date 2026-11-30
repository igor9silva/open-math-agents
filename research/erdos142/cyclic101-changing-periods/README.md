# Four-term progression-free digits shared by periods 101 and 99

The standalone package published at commit `bad6761b` combined two versions of a dependency. A clean build stopped in `TransferenciaClasses.lean` when it referred to a private lemma. The corrected transfer proof applies the public two-copy equivalence `copies_test`. The ordinary Lean kernel replayed the corrected module, including the 31-digit interval bound of width 76. [Corrected transfer proof](lean/TransferenciaClasses.lean) · [Verification record](verified-runs.txt)

Let r₄(n) denote the maximum size of a subset of an interval of n consecutive integers containing no four-term progression of positive step. A set of residues is cyclically free if it excludes the four terms of every progression with nonzero step, including steps of small order in a composite modulus. A cyclically free set of h digits in [0,w-1] modulo b gives r₄(b(t-1)+w) ≥ h r₄(t) for every t ≥ 1. Take all translates of the digits by b times a progression-free set of r₄(t) integers. A progression in the product either projects to a forbidden cyclic progression or has constant digit and projects to a progression in the original set. [Formal transfer](lean/RotacoesCiclicas.lean) · [Erdős #142](https://www.erdosproblems.com/142)

## What survives a change of period

Start with any affine copy modulo 101 of one of the sixteen specified 31-point sets. Choose at least 28 of its residues as ordinary digits in [0,m-1], with m < 101, and require them to be cyclically free modulo m. The complete finite search gives exactly m = 99, exactly 28 retained digits, and four possibilities after subtracting their least digit. The catalogue used as input has its own independent computational classification. The assertion here about these particular sixteen representatives can be reproduced without assuming that earlier classification. [Source of the sixteen representatives](https://github.com/igor9silva/open-math-agents/blob/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101/Representantes101.lean) · [The finite order-101 question](https://theoremdb.org/statements/P2622/)

All four possibilities come from catalogue index 11 (indices start at 0). In the table, remove the indicated original residues, then read the least nonnegative residues of u(x-z) modulo 101. The width includes both endpoints. The final column is the unique further residue that can be added in the whole group of order 99. [Four supports and their affine types](lean/QuatroCortesDeDuploPeriodo.lean) · [Proof of unique extension](lean/UmaAdicaoEmNoventaENove.lean)

| u | z | Removed residues | Width | Addition modulo 99 |
|---:|---:|---|---:|---:|
| 1 | 1 | 0, 15, 79 | 77 | 16 |
| 100 | 77 | 0, 15, 79 | 77 | 60 |
| 100 | 66 | 0, 15, 77 | 89 | 49 |
| 1 | 79 | 0, 15, 77 | 89 | 39 |

These are one affine class in the smaller group and two affine classes in the original field. In the field, reflections identify the two rows of each width. An affine moment invariant distinguishes the two widths. Counting ordered three-term progressions independently gives 170 in each of the first two rows and 172 in each of the last two. [Lean proof](lean/QuatroCortesDeDuploPeriodo.lean) · [Digits and audit](audit.json)

Every normalized cut has one of 100 nonzero scales and one of the 31 parent residues as its origin. There are 49,600 parent-scale-origin choices and 73 candidate periods from 28 through 100. The first implementation branches on a forbidden progression or an out-of-range digit. The second builds progression edges independently from ordered pairs. Of its 3,620,800 cases, 3,024,000 have too many out-of-range digits, 594,856 have enough disjoint obstructions, and 1,944 go to direct deletion enumeration. An arbitrary translation is covered by moving the least retained digit to zero. [First enumeration](cut_survey.cpp) · [Independent enumeration](count_dual.cpp) · [Normalization theorem](lean/TransladaOsCortesDePeriodo.lean)

The same programs also examine the 47 and 2 quartic-dilation classes of 30-point sets in the complement of a fixed quartic class modulo 101, grouped by zero or one possible restoration to 31. In the first family there are two normalized 28-point patterns at period 95, two at 97 and eight at 99. The second family yields none at size 28 in a smaller period. These counts concern the stated input families. [Source of the 30-point sets](https://github.com/igor9silva/open-math-agents/tree/23cb2b64cf97d3055a42913ba018ea6240b97da9/research/erdos142/cyclic101-singleton-quartic-intersections) · [Results and smaller sizes](audit.json)

A third, separately executed search in Lean accepted all 1,600 pages and 3,620,800 cut/period checks for the 31-point family. It starts by testing that suppressing a required model and offering a zero-step obstruction are rejected. The ordinary kernel proves soundness for an arbitrary selected page. The full numerical run uses Lean's executable evaluator. [Full Lean enumeration log](lean-enumeration.txt) · [Executable](CheckDualPeriods.lean)

## Reaching 30 points and shortening intervals

Fix the 28 digits in the first row. Among all cyclically free sets modulo 99 missing exactly s=0,1,2,3,4,5,6 of those digits, the maximum sizes are respectively **29, 28, 28, 29, 29, 29, 30**. Hence six deletions and eight additions suffice to reach 30, and fewer deletions cannot reach 30. Two exhaustive implementations agree on the maximum, the number of attaining sets and their minimum affine width through six deletions. The C++ search also gives 18 attaining sets at seven deletions and 47 at eight, with maximum 30 and minimum width 67 in both cases. The Python audit separately checks the displayed witnesses at every distance. [Independent implementations](repair99.cpp) · [Python search](repair99.py) · [Complete numerical profile](audit.json)

Lean also checks all four six-deletion examples, including the eight added digits in each case. For seven deletions the original 30-point support loses seven and gains nine. Its image under the invertible map x ↦ 41x+6 modulo 99 has the following digits. [Exchange witnesses](lean/RestaurosDosQuatroCortes99.lean)

```text
0 2 6 7 8 10 15 17 18 21 22 25 27 30 31 35 36 38 41 43 47 48 52 55 57 59 60 64 65 66
```

Lean proves the following interval inequalities for every positive integer t. They give explicit lower bounds, with the original asymptotic order still open. [Proofs](lean/UmaAdicaoEmNoventaENove.lean) · [Cyclic extremal problem of Halbeisen and Halbeisen](https://user.math.uzh.ch/halbeisen/publications/pdf/colmar39.pdf)

* r₄(99(t-1)+64) ≥ 29 r₄(t).
* r₄(99(t-1)+67) ≥ 30 r₄(t).
* r₄(9999(t-1)+6742) ≥ 930 r₄(t).

A separate search over all digits in short windows of period 99 supplied two smaller examples. Their masks give the unconditional bounds **r₄(99(t-1)+58) ≥ 28 r₄(t)** and **r₄(99(t-1)+62) ≥ 29 r₄(t)**. Both interval theorems have been replayed in the ordinary kernel. The widths in the preceding exchange profile concern descendants of the specified 28-point support at the stated deletion distances. [Two shorter constructions](lean/DoisIntervalosCurtos99.lean)

For the same multiplier 30, the period-99 example saves 2(t-1)+4 positions against this catalogue's 30-digit construction of period 101 and width 71. For the multiplier 930, combine the 31-digit width-76 block of period 101 with the 30-digit width-67 block of period 99. The two orders have constant terms 6,742 and 7,492. The shorter one puts the period-101 block in the least significant digit. More generally, arranging the blocks by decreasing diameter divided by radix minus one, starting with the least significant digit, minimizes the endpoint over all orders for every input. An adjacent exchange proves this affine-composition rule. The general optimization principle has earlier literature. [Formal ordering theorem](lean/OrdemDosBlocosCiclicos.lean) · [Period-101 comparison](lean/TrintaEmSetentaEUm101.lean) · [Kawase, Makino and Seimi](https://arxiv.org/abs/1601.05480)

## Reproduction and proof status

Run `python3 reproduce.py` with Python 3 and a C++17 compiler supporting unsigned 128-bit integers to rebuild both cut censuses, both repair searches through six losses, the C++ repair search through eight, and the independent witness audit. The program compares fresh results with the shipped receipts. [Reproduction driver](reproduce.py) · [Run record](verified-runs.txt)

For Lean, use the built [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its Lean 4.33.1 toolchain. With that toolchain's `lake` in your path, run `python3 verify.py /path/to/formal-conjectures --jobs 1`. Every module in the manifest is compiled in an empty build directory and its declarations are independently replayed. You can restrict this to an endpoint using `--endpoint UmaAdicaoEmNoventaENove`. Use `--endpoint TransladaOsCortesDePeriodo --cut-pages all` for the full executable cross-period census. The source manifest records the SHA-256 of every Lean module. [Verifier](verify.py) · [Source hashes](modules.tsv)

The interval inequalities, the four exhibited supports, their two equivalence classifications, their unique additions, the positive six-loss witness, and the soundness and normalization of the finite checker have ordinary Lean proofs. The general exclusion has a theorem conditional on its individual finite page. The run record distinguishes executable enumeration from pages evaluated and replayed in the ordinary kernel. The unrestricted maximum modulo 99 and the unrestricted optimum width of a 30-digit cyclic set are outside the enumerated families. We make no historical priority claim for the constants or the classification. [Conditional classification theorem](lean/LivroDosPeriodosMenores101.lean) · [Soundness of the search](lean/CertificaCortesDePeriodo.lean) · [Run record](verified-runs.txt)
