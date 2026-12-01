# A unique 31-point placement on four quartic pages modulo 101

Four further parts of the classification of subsets of the 101-cycle without a four-term progression have been checked in the ordinary Lean kernel. Exactly one placement survives on these four pages under the stated normalization. It has 31 points, 21 nonzero squares and 12 nonzero fourth powers, and occurs on page 15. Pages 19, 20 and 21 have no surviving placement. [Classification theorem](lean/SixteenRemaining101.lean) · [The surviving set](lean/SoleQuarticPlacement101.lean)

For the statement, let A be free with at least 31 points, at least 18 nonzero squares and at least nine nonzero fourth powers. Read the latter 25 possible positions in powers of 16 modulo 101. Choose a rotation minimizing the resulting 25-bit integer. Its quotient by 2¹⁸ is the page label. On the four stated pages, A must be the mask 1129532034263330441513347888914, with bit x denoting residue x. Its quartic word is 3978393. It is the translate by 80 of representative 6 in the zero-indexed classification catalogue. Lean also verifies the converse. [Hypotheses and reduction](lean/AfterFourQuarticPages101.lean)

| Page | Starting words | Square bounds | Whole-set bounds | Surviving leaves |
| ---: | ---: | ---: | ---: | ---: |
| 15 | 77 | 86,373 | 401,151 | 1 |
| 19 | 93 | 95,659 | 381,472 | 0 |
| 20 | 114 | 127,503 | 506,735 | 0 |
| 21 | 97 | 62,884 | 310,627 | 0 |
| Total | 381 | 372,419 | 1,599,985 | 1 |

A total of 1,972,405 leaves were checked. At the positive leaf, a set containing the required points can use only the displayed model. Splitting large trees into separately compiled subtrees preserves the include/exclude state. A single unsplit tree contained 83,531 leaves. [Soundness of the split certificates](lean/SplitClassificationTrees101.lean)

Together with pages 22 and 25, six of the 22 nonempty pages now have complete kernel certificates. A register covering the sixteen pages 0 through 14 and 18 suffices for the unrestricted classification. They contain 143,529 of the original 143,926 starting words. The independent computation gives the global maximum of 31 and its 16 affine classes. The ordinary-kernel upper bound established for all free sets is 37. [Earlier two pages](../cyclic101-first-classification-pages) · [Unrestricted upper bound](../cyclic101-bound-37) · [Computational classification](../cyclic101-final-certificates)

## Reproduction

Use Python 3.10 or later, a C++17 compiler and the pinned Lean 4.33.1 formal-conjectures project described in the 37-point bound. Keep the sibling directories for that bound, the first two pages, the final and packed certificates and the streaming verifier in the same research checkout. The first command recreates the four forests and all Lean sources in a new directory. The second compiles and replays the full dependency closure of 716 modules with the ordinary Lean kernel.

    python3 prepare.py /path/to/split-pages-work
    python3 ../cyclic101-bound-37/verify.py /path/to/formal-conjectures /path/to/split-pages-work --manifest modules.tsv --target SixteenRemaining101 --jobs 1

The four packed forests and every regenerated source matched their recorded SHA-256 digests. The 208 base modules had already been compiled and replayed in the preceding clean rebuild. Each of the 508 additional modules was compiled and replayed with those dependencies. The final theorem reports only propext, Classical.choice and Quot.sound. [Forest digests](forests.json) · [Source digests](modules.tsv) · [Verification record](receipts/verification.txt)
