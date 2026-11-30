# Prime triples with all three exponents above one sixth

For the one-restoration quantity D₁(p) of 555tery's covering problem, the proposed estimate is

    liminf over primes p of D₁(p) log(p)/p ≥ B* + J₆ > 1.16743641.

Here B* is the macro and semiprime contribution from log 22. Keep its original weights. Give weight 1/8 to each triple of distinct primes with product d in [εp,p) whose log-prime exponents belong to (1/6+ρ,1/2−ρ) and differ pairwise by at least η. The positive parameters ε,ρ,η are fixed while p grows. This extends the one-quarter cutoff in our first calculation. [Covering reduction and first calculation](README.md) · [555tery's semiprime weights](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265667984) · [555tery's three fixed bands](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265731162)

## Counting supports on a single distance

Take a positive distance s < p². Call a prime participating if it occurs in one of its admissible triple divisors. Different occurrences of a prime denote the same vertex. Assign each vertex its prime as weight. The product of these distinct weights divides s. The supports are cancellative by the bounded-ratio swap argument in the first calculation. The general Lean theorem `multiplicative_cancel` verifies that implication for triples on any finite collection of positive integer labels.

Fix one triple, with product at least εp. Six further participating primes would yield a product exceeding εp^(2+6ρ). There are therefore at most eight participating primes.

* Up to six vertices, the balanced tripartite bound of Bollobás gives at most eight edges. The earlier Lean theorem proves the needed six-site case directly. [Bollobás's theorem in Keevash and Mubayi, Theorem 1.2](https://people.maths.ox.ac.uk/keevash/papers/cancellative-stability-journal.pdf)
* On seven vertices, any two edges must intersect. Two disjoint triples would use six vertices, with product at least ε²p². The seventh vertex would make their total product exceed s. Three edges also cannot meet pairwise in the same single vertex, of prime weight q. Their three products multiplied together would be at least ε³p³. Dividing out the two extra occurrences of q gives a divisor of s, and hence the three products together are at most s q² < p^(3−2ρ). This is impossible for large p. A finite lemma now gives at most eight edges in an intersecting cancellative family of triples on seven vertices with that configuration excluded. A star obtained by adjoining a common point to each of the eight edges of the complete bipartite graph K₂,₄ attains eight in this abstract set-system lemma.
* On eight vertices, disjoint triples are excluded for the same reason. If two triples meet only in a prime q, they use five vertices. Their union product is at least ε²p²/q. The remaining three distinct primes have product greater than p^(1/2+3ρ), while q < p^(1/2−ρ). This exceeds the available product budget. Every two triples must therefore meet in at least two vertices. Such a family on eight vertices has at most six edges. To see this directly, fix two distinct edges sharing a pair. If every edge contains that pair, there are at most six choices of third vertex. Otherwise a third edge uses just one vertex of the common pair and both of the differing vertices. The intersection of these three edges then has size one. A further edge using a vertex outside their four-vertex union would have to put its other two vertices in all three edges, an impossibility. There are at most four edges inside a four-vertex union.

These bounds give total weight at most one for distances having only triple demands. The seven-site and eight-site product arguments are checked in Lean in the integer form below.

## Distances also covering earlier demands

The macroscopic-prime argument of the first calculation still applies. Every intermediate factor is bounded below by a fixed positive power of p, and no intermediate demand contains another. One macroscopic prime can coexist with at most one intermediate demand, and two macroscopic primes exclude them all.

In the presence of a triple, the semiprime demands have total weight at most 1/2 by the same star argument as before. This argument uses mutual separation within a triple, the strict upper cutoff below √p, and a fixed positive lower exponent. With any semiprime present, its large factor exceeds √p and lies outside every triple. Starting from one triple, three additional triple-scale primes would force a product exceeding εp · √p · p^(1/2+3ρ). Thus at most five triple-scale vertices participate. A cancellative family of triples on at most five vertices has at most four edges. This is another small case of the classical theorem and is verified directly in the new Lean files. The total triple weight is at most 4/8, completing the combined feasibility proof.

## The new integral

Counting the largest prime in each triple using the prime number theorem, then summing the two smaller primes by partial summation, works with the same fixed-margin limit as for the one-quarter cutoff. The inner integration for the middle exponent v runs from max(u,1/2−u) to (1−u)/2. Its lower endpoint changes at u=1/4. The new contribution is

    J₆ = J + (1/8) ∫_(1/6)^(1/4) log(1/(1−2u)) du / [u(1−u)].

In the added integral put z=u/(1−u). The integrand becomes 2 atanh(z) dz/z before the 1/8 factor, and z runs from 1/5 to 1/3. Thus

    J₆ − J = (1/4) Σ_(i≥0) [(1/3)^(2i+1) − (1/5)^(2i+1)]/(2i+1)².

All terms are positive. After truncating at i=N−1 the omitted sum is at most (1/3)^(2N+1) / [4(2N+1)²(1−1/9)]. Exact rational arithmetic gives

    0.0525828900258 ≤ J₆ ≤ 0.0525828900259
    1.1674364166623 ≤ B* + J₆ ≤ 1.1674364167124.

As before the dual applies to the number of holes outside the column of any retained point. Specializing to a column with precisely one restoration gives the stated restricted liminf. No argument here determines a matching upper bound or the leading constant of the unrestricted plateau.

## Verified statements

For the integer product lemmas let positive integer labels lie in [m,M], let their total product be at most S, and take selected triple products in [L,U). In each selected triple, any pair of labels a,b obeys U·a ≤ L·b or its reverse.

* On seven labels, S < L²m and S M² < L³ imply at most eight selected triples.
* On eight labels, S < L²m and S M < L²m³ imply at most six selected triples. This second conclusion only needs the lower product bound and the bounds on labels and total product.

For the prime application choose S=p², L=⌈εp⌉, U=p, m=⌈p^(1/6+ρ)⌉ and M=⌊p^(1/2−ρ)⌋. All strict inequalities above hold eventually for fixed margins. Lean checks the integer implications, including the sunflower product identity and the step converting separated products into a cancellative family. A second Boolean computation on masks and an independent Python search reproduce the finite combinatorial bounds. The asymptotic covering argument and the use of the prime number theorem are written proofs for review.

    python3 verify_weights.py
    python3 verify.py /path/to/formal-conjectures --jobs 2

The endpoints are `Erdos142Packing.seven_products` and `Erdos142Packing.eight_products` in [the integer product proof](lean/ProdutosSeparadosEmOitoSitios.lean). The corresponding set-system statements are [five_sites, seven_sites and eight_sites](lean/SistemasTriplosEmSetePontos.lean).
