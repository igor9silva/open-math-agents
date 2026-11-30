# Cancellative triple supports in the restricted prime plateau problem

The stronger one-sixth cutoff gives a proposed lower bound greater than 1.16743641. Lean verifies both of its new finite product bounds. The one-quarter argument below develops the initial case and the counting framework. [One-sixth theorem, proof and verification](one-sixth.md)

For primes p let D₁(p) be the minimum offset in the one-restoration problem defined by 555tery. The weighted covering argument below gives

    liminf D₁(p) log(p)/p ≥ B* + J > 1.13325611,

where the liminf runs through primes. Here B* is 555tery's macro and semiprime coefficient. The additional J uses all ordered triples of log-prime exponents between 1/4 and 1/2, up to diagonals of measure zero. Log 23 used a single subdivision into three fixed bands and obtained B* + 27/2816 > 1.12444. The comparison concerns a restriction of the prime plateau problem. The unrestricted coefficient and the existence of its limit remain open. [Original review request](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7265812644) · [555tery, log 22](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265667984) · [555tery, log 23](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265731162)

## What a distance can cover

Fix a retained point x of an affordable transversal H, a set meeting every p-term arithmetic progression in the interval of the plateau construction. Let C be the residue class of x modulo p and U the elements of H outside C. For each integer step 1 ≤ d < p, the line through x modulo d has at least p sites since the interval has length at least pd. One can choose p consecutive sites of that line containing x. Exactly one belongs to C. Hence some y in U covers d in the sense that d divides s = |y−x| and 1 ≤ s/d ≤ p−1. In the range of offsets considered, s < p². If each distance covers total weight at most one, then |U| is at least the total weight of the steps. In the one-restoration problem |U| ≤ j at offset j for the column of the restored point. Offsets j ≥ p are immaterial to the stated lower bound. [555tery's reduction and rational prime weights](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264341815)

Use the weights of log 22 with its fixed truncations. A macroscopic prime exceeds p/60, and all its demands have the form kℓ with k ≤ 8. The sum for one such prime is capped at 3/4. Semiprimes qr lie in [εp,p), with p^δ ≤ q ≤ p^(1/2−ζ) and r ≥ εp^(1/2+ζ) for fixed δ,ζ,ε > 0. Each has weight at most 1/4. The only demands added here are products of three distinct intermediate-scale primes. Unique factorization makes these steps distinct from the existing steps.

Fix ρ,η > 0. Give weight 1/8 to each product of three distinct primes in [εp,p) whose individual exponents log(q)/log(p) lie in (1/4+ρ, 1/2−ρ) and differ pairwise by at least η. These margins are fixed while p tends to infinity.

### Triple demands alone

Look at all selected triples whose product divides one integer s < p². A triple has product at least εp. Four further distinct participating primes would give product greater than εp^(2+4ρ), so at most six primes occur. Regard their three-element supports as edges on six labels, adding unused labels if needed.

These edges form a cancellative triple system. Indeed, a violation consists of distinct A,B,C with the symmetric difference of A and B contained in C. Since all sets have size three, A and B must share two labels. Write their differing primes as a and b. The two products share the same remaining factor, so both ratios a/b and b/a are strictly below 1/ε. A single admissible C cannot contain both primes, since the larger divided by the smaller is at least p^η. This contradiction holds for all sufficiently large p.

Bollobás's extremal theorem bounds a cancellative triple system on six labels by 2·2·2 = 8. Hence the total triple weight is at most one. The same finite conclusion is independently proved in Lean here. The extremal theorem dates to 1974. The application to the expanded exponent region is the contribution of this note. [Bollobás, “Three-graphs without two triples whose symmetric difference is contained in a third”](https://doi.org/10.1016/0012-365X(74)90105-8) · [Keevash and Mubayi, Theorem 1.2](https://people.maths.ox.ac.uk/keevash/papers/cancellative-stability-journal.pdf)

### Interaction with the earlier weights

* If a macroscopic prime divides s, two distinct intermediate demands cannot coexist. Each demand is squarefree with product at least εp, and each participating prime is at least a fixed positive power of p. Strict containment of two supports is impossible since the extra factor would raise the larger product above p. The product of the union of two distinct supports therefore exceeds εp times a fixed positive power of p. Including the macroscopic prime exceeds p² for large p. Two macroscopic primes exclude even one intermediate demand. With one macro and one intermediate demand their weights sum to at most 3/4+1/4. With macro demands alone the original quotient-sensitive finite inequalities apply.
* Suppose a triple and a semiprime both divide s. The semiprime edges join a small prime to a large prime greater than √p. Two disjoint edges already have combined product at least ε²p². A fifth participating prime would exceed the remaining constant factor, while the four endpoints contain only two primes below √p and cannot house a triple. Thus every two semiprime edges intersect. In a bipartite graph they form a star. For a large center the leaves have pairwise ratios below 1/ε, so any one admissible triple uses at most one leaf. If there were three leaves, a fixed triple, a disjoint whole semiprime and a further distinct leaf would give product at least ε²p² times a positive power of p. For a small center two large leaves are both outside the triple, and their product times the triple exceeds ε³p^(2+2ζ). Consequently at most two semiprime edges occur and they cost at most 1/2.
* In the mixed case a large semiprime factor lies outside a fixed triple. Two additional triple-scale primes would give total product greater than εp · p^(1/2) · p^(1/2+2ρ). There are at most four participating triple-scale primes and at most four triple supports. Their weight is at most 1/2, completing the mixed-case estimate. For distances with no triples, log 22 applies directly.

## Counting the distinct weighted steps

Write u,v,w for the increasing exponents of the three primes. On compact subregions of 1/4 < u < v < w = 1−u−v < 1/2, the prime number theorem applied to the third prime in [εp/(q₁q₂),p/(q₁q₂)) gives uniformly

    (1−ε+o(1))p / [q₁q₂ log(p) (1−u−v)].

Indeed the logarithm of the third prime differs from (1−u−v)log(p) by a bounded amount. Partial summation for the reciprocal primes q₁,q₂ gives measures du/u and dv/v. One can first use rectangles with closure inside the region and sum over disjoint rectangles, then exhaust the region. The discarded boundaries and ordering diagonals have area zero. Remove the fixed separation, endpoint margins and ε after the prime limit. The same order of limits removes the small exclusions at the jump points of the semiprime weights. This gives a contribution to the normalized lower bound of

    J = (1/8) ∫ du dv / [uv(1−u−v)]
      = (1/8) ∫_(1/4)^(1/3) log((1−2u)/u) du / [u(1−u)]
      = (1/8) ∫_2^3 log(t−1) dt/t.

The inner limits for v are u and (1−u)/2. The last substitution is t=(1−u)/u. The area of the region is 1/192, so AM–GM already gives J ≥ 27/(8·192)=9/512. With z=1−2/t the logarithm is 2 atanh(z). Expanding it and 1/(1−z) yields the positive series

    J = (1/4) Σ_(i,j ≥ 0) (1/3)^(2i+j+2) / [(2i+1)(2i+j+2)].

In log 22 the antecedent objective is B* = 137/240 + log(3)/4 + Σ_(k≥5) log((k−1)/(k−2))/k. The accompanying verifier checks the clipped macroscopic weights and all 41,286 pair inequalities in integers. It encloses each logarithm using rational bounds from the atanh series. Beyond k=n the tail of the last sum lies between 1/n and (1/(n−1)+1/n)/2 by the elementary bounds t/(1+t) ≤ log(1+t) ≤ t. With n=100000 these calculations give

    B*     ∈ [1.1148535266364, 1.1148535266865]
    J      ∈ [0.0184025846199, 0.0184025846200]
    B* + J ∈ [1.1332561112563, 1.1332561113064].

## Verification and scope

The Lean theorem `Erdos142TripleSupports.at_most_eight_products` applies to arbitrary positive integer labels on six sites. Among their twenty possible triple products take any family in [L,U). In every selected triple each pair of labels a,b satisfies U·a ≤ L·b or U·b ≤ L·a. The theorem bounds the number of selected triples by eight. The finite tables also verify that every three-subset has an index and all twenty entries are distinct. The independent Python enumeration finds fifteen eight-edge systems. For the analytic application take U=p and L=⌈εp⌉. For fixed ε and η, p^η eventually exceeds U/L.

The Lean source checks the finite extremal assertion. The mixed-case estimates, the covering reduction and the prime number theorem argument are mathematical arguments above. The numerical enclosures use exact rational Python arithmetic. The full asymptotic theorem remains open to independent review and formalization.

    python3 verify_weights.py
    python3 verify.py /path/to/formal-conjectures --jobs 2

The second command uses Lean 4.33.1, `leanchecker`, and a built checkout of the pinned formal-conjectures revision. All local dependencies are in the manifest. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
