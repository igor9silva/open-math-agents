# Sharp order of the simultaneous loss on two residue classes

Write rₖ(n) for the maximum cardinality of a k-progression-free subset of [1,n]. Let Cₖ be the minimum real c such that a single infinite k-progression-free A satisfies rₖ(n) ≤ c |A ∩ [1,n]| at every n. All progressions have positive integer difference.

For **every k ≥ 9 congruent to 3 or 4 modulo 6** the following two bounds hold.

    1/(3k) ≤ Cₖ − 1 ≤ 5/(k−7).

The upper bound holds for every k ≥ 8. Thus the order 1/k is attained on two infinite residue classes. In particular no bound o(1/k) can hold uniformly in k. The lower bound already follows by testing prefixes through 3k. Both inequalities have Lean proofs using only the standard axioms. [Main theorem](lean/PerdaDeOrdemInversa.lean)

## Why the finite obstruction works

If a free A attains every finite maximum, it must contain [1,k−1] and omit k. In the even class it must then contain every other position through 2k−2. In the odd class the same holds through 2k−1. Indeed, deleting just k from the indicated interval already hits every k-term progression there, so a second omission would fall short. For even k the odd positions now force 2k−1 to be absent. For odd k the consecutive block starting at k+1 forces 2k to be absent.

In each of the two residue classes, both forced omissions have the same residue modulo 3. Each of the other two residues is itself a k-term progression in [1,3k], so at least four positions in total must be absent. On the other hand, an explicit competitor needs only three holes:

| Residue of k modulo 6 | Omitted positions in [1,3k] |
| --- | --- |
| 3 | k, k+7, 2k+5 |
| 4 | k, k+7, 2k+4 |

Every k-term progression here has step at most 3. For each step, the positions in the table hit every possible start. Thus every free A must fall short of rₖ(n) by at least one somewhere by n = 3k. The count is at most 3k, giving the stated factor. Independently, packing suitably separated copies of finite extremizers gives Cₖ ≤ (m+1)/m once k ≥ 2⌊5m/2⌋+3. Set m = ⌊(k−3)/5⌋ to obtain the upper bound. [Hitting argument](lean/TresLacunasDePassoCurto.lean) · [Packing construction](lean/LimiarDeCinco.lean)

Finite extremizers and greedy constructions have a long history. Ahmed, Dybizbański and Snevily studied extremizers at individual lengths and symmetric greedy constructions. Moser constructed dense infinite progression-free sequences. The contribution recorded here is the two-sided rate for the best single witness at every cutoff and its formal proof. Historical priority remains unestablished. The exact asymptotic growth of rₖ(n) at fixed k remains open. [Ahmed, Dybizbański and Snevily, 2013](https://doi.org/10.37236/3007) · [Moser, 1953](https://doi.org/10.4153/CJM-1953-027-0) · [Erdős #142](https://www.erdosproblems.com/142)

The one-interval question about deleting a prescribed number of positions is also a mixed van der Waerden problem. Each deleted point can have its own color, and the remaining color must avoid a k-term progression. Landman, Robertson and Culver determined many exact thresholds in this formulation. The simultaneous condition here requires the omissions at different cutoffs to be compatible. [Landman, Robertson and Culver, §3](https://arxiv.org/abs/math/0507019)

## Reproduction

Use the formal-conjectures checkout at revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1. The verifier checks the source hashes, builds all modules from an empty directory, and independently replays their proofs. [Manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
