# Finite reductions from the collaboration with 555tery

Write w=p(p−1) and let D(p) be the first positive j for which rₚ(w+j)>(p−1)². In research logs 5–9, @555tery proposed sharper lower and upper bounds for D(p). This note gives the Lean proofs for three reductions in those arguments. The unconditional lower and upper bounds currently replayed end to end in this package and its companion are Ω(p/log p) and O(p/log log p), respectively. [Logarithmic lower bound](prime-over-log.md) · [Original research discussion](https://github.com/lefttosolve2/open-math-agents/pull/116939) · [Square-root lower bound](square-root-and-diagonal.md) · [Earlier upper bound](https://github.com/igor9silva/open-math-agents/tree/5d69175e7bb3567f2906c3c437d5029ce904b7a9/research/erdos142/sublinear-prime-offset)

## When must the holes lie on a line?

Suppose H hits every p-term arithmetic progression and L successive full rows each contain exactly one hole, at columns c(0),…,c(L−1). Set aₖ=Δᵏc(0) and D=10(⌊log₂p⌋+65). For every x<L, Lean verifies

    c(x) = Σ_{0≤k<D} binom(x,k) aₖ.

The residue conditions force d to divide c(i+d)−c(i). Vandermonde's identity and Newton interpolation give lcm(1,…,k)∣aₖ for k<L. Also |aₖ|≤2ᵏp. For a quantitative cutoff, a Chebyshev–Landau factorial ratio gives lcm(1,…,10(h+5))≥2^(11h) for every h≥0. Specifically, (10n)! n! divides (5n)! (4n)! (2n)! lcm(1,…,10n) by Legendre's formula and a floor inequality of period 20. Starting at n=5 the ratio of successive factorial quotients is at least 2048. This proves aₖ=0 whenever D≤k<L. The Newton basis result for congruence-preserving functions is classical. The application to the hole columns and their permutation property is due to 555tery. [Formal interpolation](lean/InterpolacaoDeTracos.lean) · [Factorial inequality](lean/MinimoMultiploExponencial.lean) · [Actual singleton rows](lean/GrauLogaritmicoDoTraco.lean) · [Cégielski, Grigorieff and Guessarian](https://arxiv.org/abs/1506.00149) · [Bober on height-one factorial ratios](https://arxiv.org/abs/0709.1977) · [555tery's argument](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263363927)

If m≥2 is the largest index below L with aₘ≠0, then every prime ℓ≤L with m∣ℓ−1 divides aₘ. Otherwise the degree-m Newton polynomial for px+c(x) over the field with ℓ elements permutes that field by the residue-window condition. The power sum of exponent (ℓ−1)/m rules this out. Hence, if for every 2≤m<min(L,D) the product of the primes ℓ≤L with m∣ℓ−1 exceeds 2ᵐp, then

    c(x) = c(0) + x(c(1)−c(0))   for all x<L.

This statement starts with an actual hitting set and certifies the whole finite implication. Obtaining a uniform threshold in p requires a lower estimate on the product of primes in appropriate progressions, or another way to find a prime avoiding the leading coefficient. The effective threshold in 555tery's log 8 uses Linnik's theorem. [Prime divisibility](lean/PrimosQueDetectamOCurvamento.lean) · [Prime-product criterion](lean/CertificadoDeAfinidade.lean) · [555tery's analytic argument](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391722)

## Turning grouped steps into a larger set

For 2≤d<p, assign a positive multiple g(d) of d, nonzero modulo p, with g(d)/d≤Q. Let U be the set of distinct labels g(d). The assignment need not be injective even after labels are reduced modulo p. For natural h,j,E satisfying

    j+2 ≤ p,   h < p,   2hQ ≤ ⌊p/2⌋,
    2(2+|U|+EQ) < j,   Qp³ < (E+1)⌊j/2⌋h²,

Lean proves D(p)≤j. A maximal partial matching assigns distinct columns to some labels. The finite-field incidence inequality leaves at most E unmatched labels. Two quotient counts suffice to handle collisions. Each positive label is less than pQ, so at most Q labels have a given residue. For a fixed unmatched label s there are at most Q steps d assigned to it, since each has a distinct quotient s/d in {1,…,Q}. The remaining steps are matched individually. A verified construction then restores the last old multiple of p and realizes a set of size (p−1)²+1. [Quotient counts](lean/RepresentantesAdaptativos.lean) · [Two matchings](lean/AtribuicaoAdaptativa.lean) · [Finite transfer theorem](lean/CriterioDeAgrupamentoAdaptativo.lean)

In the application proposed by 555tery, Q is about p²ᵟ, j is of order p/log p, and h is of order p/Q. The incidence bound leaves O(Q³ log p) unmatched labels and the quotient count leaves O(Q⁴ log p) individual steps. This gives o(p/log p) whenever δ<1/8 and avoids the divisor-function estimate in log 9. The adaptive divisibility covers are now formalized using finite Chebyshev estimates. The resulting upper bound combines with the unrestricted lower bound to prove the order. This implements 555tery's construction and counting strategy. [Full proof](adaptive-upper.md) [Research log 9](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649)

## The cost of restoring multiples

Suppose H is an affordable hitting set in [1,w+j], with 1≤j≤p, and restores m sites from a given column in the p−1 full rows. Then

    lcm(1,…,p−1) ≤ (w+j−1)^(m+j−1).

Indeed there is a retained site x in that column. For every positive d<p, a p-term progression of step d through x must hit an off-column hole at a nonzero distance divisible by d. There are at most m+j−1 such holes. In the old-multiples column, with m=1, this gives 11h≤2j(⌊log₂p⌋+1) whenever 10(h+5)≤p−1. In particular the order p/log p for the necessary one-restoration budget has a formal lower bound. The adaptive cover has now been verified and applied to the unrestricted first increase using this construction. [Combined theorem](adaptive-upper.md) [Restoration tradeoff](lean/CustoDeRestaurarMultiplos.lean) · [555tery's formulation of the restricted problem](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649)
