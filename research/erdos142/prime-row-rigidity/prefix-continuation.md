# Polynomial continuation and local extremizers

Let p be prime, w=p(p−1), and H a set meeting every positive-step p-term arithmetic progression in [1,w+j]. In log 11, @555tery proposes extending the Newton polynomial of a singleton run through rows that may have several holes. This gives a proposed lower bound D(p)≥p/(1100 ln p) for all sufficiently large primes. Combined with their adaptive upper construction it would give the order p/log p. The finite induction step below has a kernel proof. [555tery's request for verification](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7264166196) · [Research log 11](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925)

## The induction step

Number k+1 successive full rows starting at a chosen origin. Suppose the signed integers f(0),…,f(k−1) are distinct actual holes, with f(i) in the first i+1 rows. Assume that equality of f-values modulo any prime ℓ≤k implies equality of the corresponding indices modulo ℓ. Let E be the sum of the row surpluses in the k+1 rows. Let M≥1 bound the distance from f(k) to every hole in these rows outside the k already used.

If M^(1+E) is smaller than the product of the primes through k, f(k) must be one of those unused holes. To see this, take any prime ℓ≤k and the last ℓ rows. They contain a hole congruent to f(k) modulo ℓ. The prefix condition places the early matched holes before that window, and the other matched holes have different residues. It follows that each prime divides a distance to an unused hole. There are at most 1+E such holes. Multiplying the distances gives the contradiction if every distance is positive. This permits arbitrary signed candidates and previously used holes that have fallen behind their nominal rows. [Formal primorial continuation](lean/ContinuacaoDeUmPrefixo.lean)

When k+1 is a new prime ℓ, suppose f is represented modulo ℓ by a polynomial of degree at most m≥1. The ℓ distinct matched integers need not yet have distinct residues. Every missing residue requires a hole outside the matched set in the same prefix. Hence at most E field values are missing. If mE<ℓ−1, the value-set bound forces the polynomial to be a permutation, restoring the induction hypothesis for the new modulus. Lean checks the full step, including this accounting, starting from the original arithmetic-progression constraints. [Combined continuation step](lean/NovoModuloDoPrefixo.lean) · [Prime-field value-set theorem](lean/LacunaNoConjuntoDeValores.lean)

The value-set estimate is classical. In the proof, keep one preimage for each present value and compare the remaining values with the missing ones. Their cardinalities coincide. If D values are missing and mD<ℓ−1, their power sums agree through exponent D because sums of polynomials of degree less than ℓ−1 vanish over the field. Newton identities, with D<ℓ, make their elementary symmetric functions equal. Vieta's formula then gives the same root polynomials, contradicting the disjoint supports unless D=0. [Formal Newton identities and root comparison](lean/SomasDeterminamAsRaizes.lean) · [Wan, Shiue and Chen](https://doi.org/10.1090/S0002-9939-1993-1155603-2)

The order claim further requires initializing the globally congruence-preserving polynomial, bounding its extrapolated height uniformly, forcing a charged stopping interval for every nonaffine run in physical row coordinates, and the analytic counting of the adaptive covers for the upper bound. The geometric summation and the separate two-thirds-power lower bound have already been checked. [Geometric transfer](two-thirds-and-global-transfer.md) · [Finite upper transfer](newton-and-adaptive.md)

## An exact local test

In L complete rows of width k, with L<k, place a single hole yᵢ=ik+cᵢ in each row, with 1≤cᵢ≤k. This set hits every k-term progression in [1,Lk] exactly when all three conditions hold.

1. The columns are nonincreasing.
2. For each 1≤d≤L, the first d holes meet every residue modulo d.
3. Whenever i+d<L, yᵢ and yᵢ₊d agree modulo d.

For sufficiency, a progression of step d inside the rectangle has d≤L. In its residue class, the first d rows furnish a hole. Subsequent holes at row increments of d are at most kd sites apart. The proof checks both ends of the interval. Necessity follows from residue coverage in each d-row window. Thus tests on the holes can certify an actual local extremizer. [Equivalence in Lean](lean/CriterioLocalDasLinhas.lean)

For a finite extension of 555tery's obstruction, take M divisible by every d≤L, q+b=k, and b coprime to every d≤L. For any nondecreasing integer levels sᵢ≥0 satisfying iq+Msᵢ<k, choose cᵢ=k−iq−Msᵢ. The residues of the holes follow k+ib modulo every d≤L. All three conditions hold. The complementary set has L(k−1) sites, which is optimal by the disjoint row bound.

For prime p, L≥3 and lcm(1,…,L)<p, take q=0 and let the levels be 0 on rows 0,1 and 1 thereafter. The first two holes have the same column, and the third has a strictly smaller one. This gives a genuinely nonaffine local extremizer at this finite threshold. For just one jump the factor L+1 in the earlier sufficient size condition can be dropped. These sets live in the local rectangle. Extending one to an affordable hitting set in the full interval is a separate question. [Staircase construction, extremal size and single-jump theorem](lean/EscadasDeOmissoesLocais.lean) · [555tery's local obstruction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264013502) · [Earlier mixed-number constructions of Landman, Robertson and Culver](https://arxiv.org/abs/math/0507019)
