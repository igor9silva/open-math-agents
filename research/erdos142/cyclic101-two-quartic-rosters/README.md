# Fourteen normalized extremal placements modulo 101

Fourteen distinct 31-point subsets of the 101-cycle occur on the quartic pages numbered 14 and 18. Each avoids four-term arithmetic progressions of nonzero step. The ordinary Lean kernel proves the counts of twelve and two, disjointness of the two rosters, membership in the existing affine catalogue and all normalization conditions. [Combined theorem](lean/VerifiedPlacements.lean) · [Page 14](lean/QuarticRoster14.lean) · [Page 18](lean/QuarticRoster18.lean)

A page groups sets by the occupied nonzero fourth powers. Read the powers of 16 modulo 101 in cyclic order, choose the least rotation of the resulting 25-bit word, then divide by 2¹⁸ and round down. The normalized sets here contain at least 18 nonzero squares and at least nine nonzero fourth powers. Each record in the machine-readable table gives a decimal bit mask together with the zero-indexed class, the multiplier, the translation and the quartic word. Bit x of the mask denotes the residue x. The affine map is x ↦ ux+v. [Fourteen witnesses](placements.json) · [Formal definitions](lean/TypedQuarticPages.lean)

| Page | Canonical starting words | Search leaves | Positive placements | Affine classes represented |
| ---: | ---: | ---: | ---: | --- |
| 14 | 398 | 2,618,559 | 12 | 2, 3, 4, 5, 7, 8, 10, 12 |
| 18 | 471 | 3,158,470 | 2 | 14, 15 |

The C++ search regenerated both complete forests. An independent Python enumeration took every affine image of the 16 catalogue representatives, selected the normalized images on these two pages, and matched every surviving leaf, including its starting word. All 5,777,029 leaves and both forest digests agree with the first generation. Lean verifies the exhibited placements. Certifying their exhaustiveness on these pages still requires replay of all the negative leaves. The conditional reduction states precisely how certificates for these two pages would leave just pages 0 through 13 for the full classification. [Conditional reduction](lean/CombineQuarticPages.lean) · [Forest digests](forests.json) · [Previously certified pages](../cyclic101-split-classification)

## Reproduction

Use the sibling directories and pinned Lean 4.33.1 project specified in the earlier classification. Python 3.10 or later and a C++17 compiler are required. The first command regenerates the base, the new forests and all 721 pinned Lean sources. If the earlier four-page preparation has already run, add `--base /path/to/its/output` to reuse it. Every source digest is checked in both modes. The second command replays the proof of the fourteen witnesses in a fresh directory. [Earlier sources](../cyclic101-split-classification) · [Verifier](../cyclic101-bound-37/verify.py) · [Manifest](modules.tsv)

    python3 prepare.py /path/to/roster-work
    python3 ../cyclic101-bound-37/verify.py /path/to/formal-conjectures /path/to/roster-work --manifest modules.tsv --target VerifiedPlacements --jobs 1

The five additional Lean modules were compiled and replayed against the 716-module base used by the earlier four-page theorem. The final declarations report only `propext`, `Classical.choice` and `Quot.sound`. [Verification transcript](receipts/verification.txt)
