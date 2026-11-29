# A quadratic obstruction to attaining every prefix maximum at prime lengths

Let rₚ(n) be the largest size of a p-term-progression-free subset of {1,…,n}. Define Cₚ as the least factor for which one infinite p-term-progression-free set A satisfies rₚ(n) ≤ Cₚ |A ∩ [1,n]| at every cutoff n. For every prime p ≥ 3, the Lean theorem `square_obstruction` proves that each free A misses a maximum at some n ≤ p², and that Cₚ ≥ 1+1/p². [Lean proof](lean/UmaTrocaNoQuadradoPrimo.lean)

The classical greedy p-Stanley sequence consists of the nonnegative integers whose base-p digits avoid p−1. Translate by one to work on positive prefixes. At p² its size is (p−1)². A set that attains every prefix maximum up to p² must agree with the translated greedy set there. [Digit proof](lean/DigitosGulososPrimos.lean) · [Prefix rigidity](lean/NenhumPrimoAtingeUm.lean) · [Sawhney and Tidor on p-Stanley sequences](https://arxiv.org/abs/1506.07941)

Here is a competing set on the same interval. Delete jp for 1 ≤ j < p. Also delete p²−e for e = 2,…,p−1 and e = p+1. This removes at most 2p−2 points. The remaining set has at least (p−1)²+1 points. For step p the holes meet every residue class. For any other possible step d, necessarily d ≤ p+1, and p consecutive terms traverse all residues modulo p. To avoid the deleted multiples, the progression would have to end at p². For d ≥ 2 its preceding term is deleted. For d = 1 the term two places earlier is deleted.

The first horizon at which attaining every prefix maximum becomes impossible lies strictly above p(p−1) and at most p². Up to p(p−1), the positive nonmultiples of p form one common optimizer at all cutoffs, with rₚ(n)=n−⌊n/p⌋. Any p-term progression there has step below p, so it meets a multiple of p. Disjoint consecutive blocks of p terms prove the converse bound. The bracket determines the first failure to relative error at most 1/(p−1). [Exact prefixes](lean/PrefixosExatosAntesDoQuadrado.lean) · [First failure theorem](lean/PrimeiroDefeitoNosPrimos.lean)

There is a stronger multiplicative obstruction, **Cₚ ≥ 1+1/(p−1)²**. A general first-disagreement argument bounds the denominator of a missed maximum by the size of the greedy set. As long as the witness has at most that many points, avoiding an integer deficit forces every selected point to agree with the greedy trace. At p² the competing construction makes such agreement insufficient. [General lemma](lean/RigidezDeUmPrefixoGuloso.lean) · [Prime factor bound](lean/PrimeiroDefeitoNosPrimos.lean)

The finite interval construction and its application to a simultaneous prefix bound are verified in Lean. Mixed van der Waerden numbers study how many holes suffice in one interval and include related exact values. Historical priority for this particular exchange or its simultaneous consequence is unestablished. The fixed-length asymptotic problem remains open. [Maran, Reddy, Sharma and Tripathi](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Landman, Robertson and Culver](https://arxiv.org/abs/math/0507019) · [Erdős #142](https://www.erdosproblems.com/142)

## Reproduction

Use Lean 4.33.1 and formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The script checks pinned source hashes and independently replays each compiled module. [Manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
