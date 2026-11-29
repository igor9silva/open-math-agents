# The two-extra-color conjecture of Maran, Reddy, Sharma and Tripathi

**Proposed computer-assisted proof, 29 November 2026.** For every prime p>3, the mixed van der Waerden number w₂(p;p+2) equals p(p−1)+3. This is Conjecture 4.2 on page 900 of the authors’ 2018 paper. We give a uniform argument for p≥256. A short calculation with divisors and singleton rows brings the direct transversal search down to the ten primes 5 through 37. All the finite computations have been run. The uniform part for every prime p≥256 has an end-to-end Lean proof. The small cases p=5,7 also have Lean proofs. Independent review and complete kernel verification of the intervening finite range remain open. [Uniform Lean theorem](lean/PlatoComUmParIgual.lean) [Original paper](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Lean sources and verification instructions](README.md) · [Finite checks](frontier_check.py)

### Reduction to omitted sites

Put w=p(p−1) and N=w+3. In a coloring avoiding all the specified monochromatic progressions, the first p+1 colors are singletons or empty. Their union H must meet every p-term progression of positive step in [1,N], and |H|≤p+1. Conversely, such a hitting set gives an avoiding coloring. At N−1 there is one. Give distinct singleton colors to the p−1 positive multiples of p through w and the two sites w+1,w+2. A p-term progression contained in [1,w] has step below p and visits every residue modulo p. It remains to exclude H at N. [Formal equivalence with the extremal function](lean/MaranEquivaleAoPlato.lean)

Write the first w sites as p−1 consecutive rows of width p. Every full row contains at least one hole. At most two full rows have more than one, counting multiplicity beyond the first. Put A=⌊(p−1)/3⌋. At least one of the first three disjoint blocks of A rows therefore consists of singleton rows. [Disjoint-block lemma](lean/PrimeiraPosicaoLivre.lean)

### A constant band

In any singleton run label the hole columns c₀,c₁,… in [1,p]. They are nonincreasing, since an upward step would leave p consecutive sites unhit. In any d consecutive full rows there must be a hole in every residue modulo d. In a singleton window those d residues each occur once. Comparing consecutive windows implies k divides cᵢ−cᵢ₊ₖ whenever both indices are in the run. Two adjacent singleton holes have opposite parity, so every drop in their columns is even. [Formal trace and congruences](lean/LinhasDeUmaUnicaAusencia.lean)

There are at most three drops of size 2. The corresponding pairs of holes differ by p−2, so the later site of each pair is not the first hole in its residue modulo p−2. Every residue modulo p−2 is hit, by considering the first p(p−2) sites. Among at most p+1 holes there are thus at most three nonfirst sites for this modulus. The later sites in our list of pairs are distinct.

For p≥64 the run of length A has an equal adjacent pair. Otherwise its total drop is at least 4(A−1)−6, since all positive drops other than 2 are at least 4. This is at least p by A≥(p−3)/3, while the total drop is at most p−1. Put u=⌊√p⌋, s=u+1. As u≥8 gives u²≥6u+10, we have A≥2s+1. Let two adjacent entries equal c. At least one endpoint is at distance t≥s from the nearer of the two rows. The difference between that endpoint’s column and c is divisible by t and t+1, hence by t(t+1)>p. Its absolute value is less than p, forcing equality. Monotonicity gives equality on the entire span. Its far end now supplies two adjacent equal rows at distances at least s and s+1 from every row on the still unfilled side. The same product proves constancy everywhere.

For p=41,43,47,53,59,61 a tiny exact enumeration yields the same constant band. Translate the columns to put the first at p. Append every column between 1 and the preceding column. At row distance k, discard a choice if k does not divide the column drop Δ. Also discard it if k p−Δ is divisible by any d with k<d≤A, because the two holes then share a residue in a d-row window containing both. At most three adjacent drops may be 2. There is exactly one normalized length-A trace for each of these six primes, namely the constant trace. The proof up to this point uses a relaxation of actual hitting sets, so exhausting it suffices. [Trace enumeration](frontier_check.py)

### The first retained site beside a constant band

Let c be the common column of the A holes. Some site in that column is retained. Indeed the first three columns each contain a step-p progression of length p. Omitting the entire column c would cost p holes if c≤3 and p−1 otherwise. Hitting the other required columns would raise the total to at least p+2 in either case.

View column c in its natural order and extend the constant band through consecutive holes in that column until a retained site x occurs on one side. Starting from x and going back towards the band, all of x±p,…,x±Ap are holes for one fixed sign. They are actual sites, including when x lies in the final short row. Take the interval J of exactly Ap sites from the first site next to x through x±Ap. It contains these A prescribed holes. The two intervals outside J have total length N−Ap. The sum of the integer quotients of their lengths by p is at least ⌊N/p⌋−A−1=p−2−A. This many disjoint p-term step-one progressions outside J each need a hole. Hence J contains at most (p+1)−(p−2−A)−A=3 further holes. [First retained site](lean/PrimeiraPosicaoLivre.lean) · [Interval budget with both endpoints](lean/OrcamentoDeUmaFaixa.lean)

For each d=1,…,A take the progression of p terms starting at x in that same direction. Every further site lies in J. Its terms other than x are x±td with 1≤t≤p−1. None is prescribed because p is prime, d<p and p does not divide td. Thus one of the three further holes intercepts it. Write S for the positive distances of these further holes from x, retaining only distances at most (p−1)A. We have proved the following necessary condition.

> There are at most three positive integers in S such that, for every 1≤d≤A, some s∈S has the form s=td with 1≤t≤p−1.

The [Lean theorem](lean/CoberturaNaPrimeiraPosicao.lean) gives the general version with j extra sites and at most j distances. It includes the end of the partial row and both possible directions.

### Excluding the distances

The least common multiple M of 1 through A divides the product of the members of S. Thus M≤((p−1)A)³≤p⁶. The binomial inequality 2ᴬ≤(A+1)M gives 2ᴬ≤p⁷. Write L=⌊log₂ p⌋+1. Then A≤7L and p≤3(A+1)≤21L+3. For p≥256, taking k=⌊log₂ p⌋ contradicts 2ᵏ>21(k+1)+3. This last inequality holds at k=8 and persists upon doubling. [Binomial inequality in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L315-L327)

For every prime from 71 through 251, direct integer arithmetic gives M>((p−1)A)³. The remaining primes at least 41 are 41,43,47,53,59,61,67. For each of them two separate algorithms exclude the necessary condition. The first chooses an unmet d and tries each of its p−1 possible multiples before recursing on the remaining steps, to depth three. The second partitions the steps among at most three groups. A group G can share a distance precisely when lcm(G)≤(p−1)min(G), in which case the lcm itself works. Both algorithms exhaust their possibilities in the supplied Python program. [Divisor and partition checks](frontier_check.py)

Finally the ten primes below 41 are 5,7,11,13,17,19,23,29,31,37. At each, the exact interval search exhausts all hitting sets of size at most p+1. For every step it tracks the last hole of each residue line. A further hole must occur before its line acquires p consecutive empty positions. The disjoint p-blocks in each line's remaining suffix give a necessary lower bound on the number of holes still needed. The program branches on every next site allowed by these conditions. A direct subset enumerator checks it on smaller inputs. The first two prime values also appear in the original paper. [Search source](ray_search.cpp) · [Earlier independent search and small Lean cases](https://github.com/igor9silva/open-math-agents/tree/34ee3c5e29dc9f453b6fea90483347e432225fc5/research/erdos142/prime-first-horizons)

Run the finite checks with the following commands. The second also rebuilds the C++ program and repeats all ten interval exhaustions.

    python3 frontier_check.py
    python3 frontier_check.py --small-search

The argument concerns the specific mixed van der Waerden conjecture. The main fixed-length asymptotic question in Erdős #142 remains open. Sim, Tan and Wong (2021) study the range with at most k colors at length k. The present formula uses p+2 colors at length p. We have not established historical priority for this proof. [Erdős #142](https://www.erdosproblems.com/142) · [Sim, Tan and Wong](https://doi.org/10.4134/BKMS.b200718)
