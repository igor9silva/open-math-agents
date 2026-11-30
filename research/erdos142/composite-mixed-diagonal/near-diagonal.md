# Exact values throughout an interval of quadratic length

The later disjoint-interval argument extends the exact range to the whole prefix and to progressions deeper in a prime gap. [Extended formulas and attribution](prime-gap-profiles.md)

Let p≥37 be a prime such that p+2 is composite. Write

    S = max(17, 1 + floor((p+5)/4)),     L = 2S+2.

At every integer N with Lp+4 ≤ N ≤ p(p+1)+1,

    rₚ₊₂(N) = N − floor((N−4)/p).

At the very next integer, the right-hand side exceeds the correct value by exactly one. Thus the formula includes the final partial period. For example p=43 gives r₄₅(N) at all 342 integers from 1552 through 1893. As p grows, the interval contains p²/2+O(p) integers. Both p and the progression length vary in this statement. Erdős #142 asks for an asymptotic formula at fixed length. [Interval formula and first break in Lean](lean/FormulaNumIntervaloQuadratico.lean) · [Erdős #142](https://www.erdosproblems.com/142)

For every L ≤ c ≤ p, the underlying mixed-number identity and uniqueness statement are

    w₂(p+2;c) = cp+4.

At length cp+3 the only hitting set using at most c−1 sites is {2+p,2+2p,…,2+(c−1)p}. These c−1 sites form the lower-bound construction of Landman, Robertson and Culver in this range. Their 2005 sufficient conditions for equality in the parameter-two case include k≥2c−3. Here k=p+2 and c extends to p. Their paper already uses uniqueness at the last admissible length as a proof strategy. Sim, Tan and Wong subsequently studied the range 2≤c≤k. We located their abstract and could not verify which of these formulas occur in their full article. Historical priority is undetermined. [2005 paper, Theorem in §3](https://math.colgate.edu/~aaron/pap/Mixedvdw.pdf) · [Sim, Tan and Wong, 2021](https://knova.um.edu.my/research_publications_2021_2025/9844/) · [Construction in Lean](lean/DiagonalUnicaDeLandman.lean)

## Proof of the upper bound and uniqueness

Suppose at most c−1 holes meet every progression of length p+2 in an interval of length N≥cp+3. There are c−2 consecutive complete rows of width p+2. Each needs a hole, so at most one extra hole is available. One of two disjoint blocks of S rows has exactly one hole in each row. The earlier parity, divisibility and equal-pair argument forces consecutive holes in that block to have spacing p. The definition of S ensures that a constant block is impossible and that the only remaining slope is two. [One-surplus row and boundary lemmas](lean/UmaSobraEExtremosEstreitos.lean) · [Trace rigidity](lean/TracoDaDiagonalComposta.lean)

Put A=⌈p/4⌉. Extend the holes of spacing p to a maximal chain a,a+p,…,a+(B−1)p. At a missing neighboring site x more than 2A positions from the boundary, shifted progressions of step d=1,…,A force a hole at a positive distance td with 1≤t<p. A closed window of A(p+2)+1 sites contains the A known anchors and at most two further holes, by packing the portions outside the window. Two distances would have to serve all these steps. This is impossible. The finite tests for p≤511 are replayed in Lean, and a least-common-multiple bound covers all larger p. Reflection gives both inequalities a≤p+2A and N<a+Bp+2A. This sharpens the earlier p-site boundary allowance. The shifted-progression argument was suggested in the prime-row work by 555tery. [Quarter-width obstruction](lean/DivisoresEmUmQuarto.lean) · [555tery’s research log](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318)

If B≤c−2, those inequalities give N<(c−1)p+4A≤cp+3, a contradiction. Thus the chain accounts for all c−1 holes. Meeting the first and last progressions of step one forces its first site to be p+2 and N=cp+3. Conversely, the displayed chain meets every progression at this length. The mixed numbers give the minimum number of omissions at each intermediate N. The neighboring threshold w₂(p+2;p+1)=p(p+1)+2 supplies the last incomplete period. [Rigidity, mixed numbers and staircase](lean/FaixaExataDosNumerosMistos.lean) · [Neighboring threshold](lean/ConjecturaEExtremosDaDiagonal.lean)
