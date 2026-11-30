# The composite diagonal of the mixed van der Waerden table

Maran, Reddy, Sharma and Tripathi asked whether w₂(p+2;p+2)=p(p+1)+3 whenever p is an odd prime and p+2 is composite. The Lean kernel verifies this identity, their Conjecture 4.1, for every prime in its stated domain. Here w₂(k;k) is the first length for which k−1 singleton color classes cannot hit all k-term arithmetic progressions of positive step. In the extremal-set formulation, the fewest sites needed to hit those progressions in [1,n] equal n−rₖ(n). The original fixed-k asymptotic in Erdős #142 remains open. [Original paper, p. 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16) · [Erdős #142](https://www.erdosproblems.com/142)

## Profiles and coincidences between primes

A disjoint-interval proof gives an exact formula for the entire initial segment of rₚ₊₂ through p(p+1)+3 and for quadratic-length ranges at many other progression lengths. Arbitrarily many consecutive extremal functions can agree on arbitrarily long intervals close to the square of their progression lengths. At p=1327, eleven functions agree on 1,686,030 specified endpoints. [Statements, proofs, sources and finite replay](prime-gap-profiles.md)

At 1327² the eleven lengths 1329,…,1339 all have maximum 1,759,603. There are respectively 4,6,…,24 distinct maximizing sets. The complete interval classification identifies the sets and counts their extensions in both parameters. [Families of largest sets and proof](optimizer-families.md)

## The last colorable interval

At n=p(p+1)+2, Lean classifies every largest progression-free subset for every admissible p. Each has p²+1 points. There are exactly 2(p+2) regular patterns, parametrized by a boundary column and a single hole in the opposite column, plus eleven exceptions at p=7 and one at p=13. One site earlier there is a unique optimizer. With m=p(p+1), the exact values of rₚ₊₂ at m,m+1,m+2,m+3 are p²,p²+1,p²+1,p²+1. The neighboring mixed number w₂(p+2;p+1) is m+2. [Classification, proof and small cases](extremizers.md) · [All-prime Lean statements](lean/ConjecturaEExtremosDaDiagonal.lean)

For p≥37, the neighboring thresholds also determine the entire extremal function on a quadratic-length interval. If L=2 max(17,1+⌊(p+5)/4⌋)+2 and Lp+4≤N≤p(p+1)+1, then rₚ₊₂(N)=N−⌊(N−4)/p⌋. At the next integer the formula exceeds the optimum by one. [Proof, exact range and historical scope](near-diagonal.md)

## What was checked

Lean and leanchecker verify the formula and the complete classification at the last colorable interval for every admissible p. Above 40 the argument uses rigidity of a row trace and extension of a diagonal. Below 41 the only cases are p=7,13,19,23,31,37. For those cases the formal proof enumerates surplus placements and rejects every unlisted set with a certificate of explicit arithmetic progressions and exclusions. A separate check proves every listed set is feasible at the short length and misses an explicit progression when the interval is extended. The same certificate determines the exact mixed number. Human mathematical review is welcome. [Full theorem](lean/ConjecturaEExtremosDaDiagonal.lean) · [Soundness of the finite classifications](lean/ClassificacaoFinitaDaDiagonal.lean) · [Passage from a list to the threshold](lean/ConsequenciasDaListaDeOtimos.lean) · [Two adjacent thresholds and four exact values](lean/IntervaloComUmUnicoOtimo.lean)

The table records the independent C++ row search at the first uncolorable length. Both exhaustive programs also enumerate the entire feasible family one site earlier for all seven rows through p=43. The 2005 paper of Landman, Robertson and Culver treats mixed numbers with fewer colors than the progression length. The 2021 paper of Sim, Tan and Wong revisits that range, including equality of the two parameters. We have checked its abstract. Priority for the identities and classification derived here remains unestablished. [Landman, Robertson and Culver](https://arxiv.org/abs/math/0507019) · [Sim, Tan and Wong](https://knova.um.edu.my/research_publications_2021_2025/9844/)


| p | Progression length | w₂(p+2;p+2) | States in the row search |
|---:|---:|---:|---:|
| 7 | 9 | 59 | 21,446 |
| 13 | 15 | 185 | 52,309 |
| 19 | 21 | 383 | 199,571 |
| 23 | 25 | 555 | 484,792 |
| 31 | 33 | 995 | 1,401,759 |
| 37 | 39 | 1,409 | 2,996,452 |
| 43 | 45 | 1,895 | 5,847,547 |

At p=7 the value already appears in Table 3 of the paper. The six entries beyond it were independently checked here. Historical priority for these values and for the general argument is unestablished.

## Proof

Put k=p+2 and N=p(p+1)+3=(p−1)k+5. The authors give the lower-bound coloring at N−1. Use singleton colors on 1 and on 2+ip for 1≤i≤p. For 1≤d<p, the middle p terms of any k-term progression visit every residue modulo p. If its first term is greater than 1, its middle term congruent to 2 lies strictly between 2 and N−1 and is therefore a singleton. At step p the only starts are 1 and 2, and each progression meets a singleton. [Theorem 2.1 of Maran et al.](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=4)

For the upper bound, suppose a set H of at most p+1 holes meets every k-term progression in [1,N]. Each of the p−1 full rows of width k needs a hole. Only two holes remain outside this requirement. Thus one of three disjoint consecutive blocks of A=⌊(p−1)/3⌋ rows has exactly one hole per row. Let cᵢ be its column in local row i. The sequence is nonincreasing, d divides cᵢ−cᵢ₊d, and every adjacent drop is even. These properties follow by considering k-term progressions across successive windows of d rows.

**The spacing of the holes.** In a long block a pair of equal columns propagates to all columns. This follows from divisibility by two consecutive integers of the difference to any sufficiently distant column, followed by monotonicity. A constant block is impossible. If d is the least prime factor of the composite k, then d≤√k. In d consecutive rows all holes of a constant block would have the same residue modulo d, whereas the block contains a full k-term progression in each residue. Consequently all column drops are at least two. If none equals two, parity forces a drop of at least four at each step, exceeding the available k columns. The modified sequence cᵢ+2i is bounded, nonincreasing, has the same divisibility property and now contains an equal pair. It is therefore constant. The actual holes in this block are spaced exactly k−2=p apart. The proof gives the needed block lengths for all p≥47. At p=43, a central pair in a block of 14 rows is handled directly with the divisors 6, 7 and 13. [Column argument](lean/TracoDaDiagonalComposta.lean) · [Central pair](lean/DiagonalCompostaDesdeQuarentaUm.lean)

**Continuing the diagonal.** Extend these holes to a maximal consecutive chain of sites of step p. Suppose x is the first missing site at one end, away from the interval boundary. Reflect the interval if necessary so the nearest A anchors are x+p,…,x+Ap. For each d≤A, the k-term progression from x−2d to x+(p−1)d has to meet H. Its anchor-free property uses p prime and d<p. It supplies a further hole at a positive distance vd from x with 1≤v≤p−1. All candidates lie in an interval of Ak+1 sites containing the A anchors. The two pieces outside it have total length (p−1−A)k+4 and together require at least p−2−A holes, by packing length-k intervals. At most three nonanchors remain in the middle. Thus three distances would have to serve every d≤A. The divisor-cover bound from the earlier prime-row work excludes this for all p≥41. This adapts 555tery's shifted-progression argument to lengths two larger than the prime anchor spacing. [Boundary and budget lemmas](lean/FronteiraDaDiagonalComposta.lean) · [555tery's research log 7](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318) · [Divisor tests](lean/CertificadosDePassos.lean)

**The endpoints.** Write a for the first site in the maximal chain and B for the number of sites. The preceding argument gives a≤2p and a+Bp>N−p=p²+3. So B≥p−1. The three k-term step-p progressions starting at 1, 2 and 3 must all meet H. If the chain occupies a different residue, they require three more holes. If its residue is one of 1,2,3, then a≤p+3, so B≥p, and the other two progressions require two more holes. Either case needs at least p+2 holes. [Endpoint argument](lean/ExtensaoDaDiagonalComposta.lean)

## Reproduction

Use Lean 4.33.1 with the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). With its mathlib dependencies built, run the following in this directory.

    python3 verify.py /path/to/formal-conjectures
    python3 verify_finite.py --both
    python3 verify_classification.py --both
    python3 regenerate_classification.py

The first command checks source hashes, compiles the import closure and independently replays its proof objects. The previous contributors whose modules it uses are identified by immutable URLs in modules.tsv. The finite verifier compiles both C++ programs, checks positive colorings directly against every progression and exhausts the finite upper bounds. The row program tries each possible clean third, then adds whole rows while enforcing every completed progression and the budget of two excess holes. The ordered-hole program instead places holes from left to right, using residue-line deadlines and disjoint packing bounds. It shares neither the singleton-block assumption nor the row extension. The row search also checks p=43 independently of its kernel proof. [Row search](band_search.cpp) · [Ordered-hole search](ray_search.cpp) · [Finite audit](verify_finite.py)
