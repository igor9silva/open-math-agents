# First incompatible prefixes at prime lengths

Let rₖ(n) be the largest cardinality of a subset of [1,n] containing no k-term arithmetic progression of positive step. Let F(k) be the first H by which every such set has fallen short of at least one rₖ(n), n ≤ H. At a prime p ≥ 3 put w=p(p−1) and b=(p−1)².

**Lean theorem.** For every n ≥ w, F(p) ≤ n if and only if rₚ(n)>b. The ascending greedy set has b elements at w and cannot add any of the next p−1 points. A set achieving every prefix maximum must follow that trace. At p² an explicit exchange already beats b. Monotonicity gives the criterion beyond the square. [Plateau criterion](lean/PlatoNoQuadradoPrimo.lean) · [All horizons](lean/LimiarDeMaranNoPlato.lean)

For c ≥ p, the mixed van der Waerden number w₂(p;c) equals b+c **exactly when b+c < F(p)**. Here c−1 colors may be used on at most one point each, while the remaining color must avoid p-term progressions. The minimum number of singleton sites in [1,n] is n−rₚ(n). It is nondecreasing in n. The displayed equivalence identifies the full sharpness range of the lower bound in Theorem 2.1 of Maran, Reddy, Sharma and Tripathi. Lean verifies the equivalence using this extremal definition of w₂. [Formal statement](lean/LimiarDeMaranNoPlato.lean) · [Maran et al., 2018](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

For p=2t+1 ≥ 5 we construct b+1 points by w+t+2. Retain the old holes p,2p,…,(p−2)p. For each 1 ≤ s ≤ t+2 omit (p−2)p+s, except that s=t+1 is moved to w+t+1. Step p hits its own column. Other steps must hit an old hole or pass through w. For d≥2 there is a multiple of d in [t+1,2t], and the corresponding point below w is missing. Step one meets one of two holes separated by p−1. In particular w₂(p;c)>b+c for every c≥p+⌊p/2⌋+1. [Construction and proof](lean/MeiaLinhaNoQuadradoPrimo.lean)

## Finite values and level of verification

| p | F(p) | rₚ(F−1) | rₚ(F) | Verification |
|---|---:|---:|---:|---|
| 3 | 9 | 4 | 5 | Lean kernel |
| 5 | 24 | 16 | 17 | Lean kernel |
| 7 | 46 | 36 | 37 | Lean kernel |
| 11 | 115 | 100 | 101 | Lean witness and reduction, two exhaustive C++ searches |
| 13 | 161 | 144 | 145 | Lean witness and reduction, two exhaustive C++ searches |

In each row the count increases by at most one in extending an interval by one point. The three fully formal rows recover entries implied by Table 3 of Maran et al. At p=11 and 13 the searches give w₂(11;13)=113 and w₂(13;15)=159, verifying two instances of their Conjecture 4.2 beyond the lengths in that table. They also give w₂(11;14)=114 and w₂(13;16)=160. Historical priority for the larger finite values has not been established. The general conjecture and Erdős #142 remain open. [Small exact values](lean/HorizontesTresCincoSete.lean) · [Explicit positive witnesses through p=23](lean/TestemunhasEsparsasPrimas.lean)

One enumerator splits the interval into complete rows of length p and one possible partial row. It considers every subset of each row allowed by the hole budget and checks all progressions ending in that row. The other enumerates the holes in increasing order. For each step d, each residue line has a deadline p steps beyond its last hole. Its untouched tail requires at least the integer quotient of its length by p more holes. The residues of any one step are disjoint, so their requirements may be added. Each recursive call either finds a witness or exhausts all possible next holes. Adding holes preserves the hitting property, which justifies testing an exact budget in the row search. A separate Python loop tests returned witnesses directly and compares both implementations with direct subset enumeration on small inputs. [Row search](row_search.cpp) · [Residue-line search](ray_search.cpp) · [Reproduction script](verify_search.py)

The extended script also checks the individual cases p=17,19,23,29 of Conjecture 4.2 with the residue-line search. These additional upper bounds use one conventional exhaustive program. They establish no exact value of F at those four primes. Corollary 2.6(ii) of Maran et al. and the formal sharpness criterion imply F(p)>w+2 for every odd prime. Thus infinitely many lengths are exceptions to the earlier density-one formula. The corollary is a literature input to this last inference. [Density-one result](https://github.com/igor9silva/open-math-agents/tree/9d87a10d96b77099aa49a946b9776cc909bbe460/research/erdos142/universal-prefix-deficit) · [Maran et al., Corollary 2.6](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

## Reproduction

The Lean endpoints use standard kernel axioms. The finite negative certificates for p=3,5,7 use kernel reduction. The p=7 search splits at the eighth position so each proof can be replayed within the memory limit. For p=11,13 full Lean certification of the negative searches remains open. The two searches require a C++17 compiler and Python 3. [Formal search soundness](lean/VarreduraDeLacunas.lean) · [Manifest with source hashes](modules.tsv)

    python3 verify_search.py
    python3 verify_search.py --extended
    python3 verify.py /path/to/prepared/formal-conjectures

Use Lean 4.33.1 and formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The verifier rebuilds the dependency closure and runs leanchecker on each module. The pinned imports include results by Connor Anderson and witeg4. This package was developed with OpenAI Codex after the 28–29 November 2026 Left to Solve marathon. The contribution appears to be the link between a simultaneous prefix optimizer and the sharpness range of a row of mixed numbers, together with the exchange and checked instances. [Project discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019)
