# A formally verified upper bound of 45 modulo 101

Every subset of the residues modulo 101 with no four-term arithmetic progression of nonzero step has at most 45 points. The theorem is Erdos142PolyCertificate46Data.upper. Two independent exhaustive searches give the exact maximum 31. The remaining gap in a proof entirely checked in Lean is 14. [Final Lean theorem](lean/ExclusaoCiclica46.lean) · [Finite question P2622](https://theoremdb.org/statements/P2622/) · [Published 31-point witnesses and classification](https://github.com/igor9silva/open-math-agents/tree/389c491a5690e904fb4dce314ad7fe880762dcb2/research/erdos142/optimal-31-mod-101)

A signed polynomial of degree four on 15 consecutive positions has 1,835 nonconstant terms. Lean verifies nonnegativity on every locally admissible window using bitwise integer arithmetic, then groups its terms into 159 affine types. Cancellation leaves three incidence moments. Summing over the 10,100 invertible affine maps gives

    74·10,100 + 32,269·100m + 67,210·m(m−1) − 3,172·m(m−1)(m−2).

At m = 46 this integer is −596,260. Every window of a progression-free 46-set would have nonnegative contribution. Larger sets contain a 46-point subset. [Local positivity](lean/JanelaPositiva46.lean) · [Orbit equalities](lean/SimetriasLocais46.lean) · [Integer coefficients](quartic-15.json)

## Reproduction

Use a prepared formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and its matching Lean 4.33.1 toolchain. The first command hashes and builds all sources in a fresh directory and replays them with leanchecker. The second enumerates all 32,768 masks, checks all 12,903 admissible ones, and computes the moments independently over the integers. The original floating-point search is unnecessary for either verification.

    python3 verify.py /path/to/formal-conjectures
    python3 audit.py quartic-15.json
