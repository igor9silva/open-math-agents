# Simultaneous extremizers are impossible for almost every progression length

Let rₖ(n) be the maximum cardinality of a k-progression-free subset of [1,n], with positive integer difference. For k ≥ 3 write Cₖ for the least real c such that one infinite k-progression-free A satisfies rₖ(n) ≤ c |A ∩ [1,n]| at every n. The minimum exists. [Definition and attainment](lean/MelhorFatorDePrefixos.lean)

**The integers k ≥ 3 with Cₖ = 1 have natural density zero.** Thus almost every forbidden progression length forces a loss at some finite cutoff, for every possible choice of A. The statement concerns density over lengths k. The extremal count being compared at each cutoff n is exact. [Density theorem](lean/DensidadeDaPerda.lean)

There is a quantitative form. For every ε > 0 there exists an integer Q ≥ 3 such that, for all sufficiently large N, at most εN integers k < N satisfy Cₖ < 1+1/(Qk). The explicit upper bound Cₖ−1 ≤ 5/(k−7) holds for all k ≥ 8. Together these give upper and lower bounds of order 1/k after discarding a set of arbitrarily small upper density. The lower constant can depend on the discarded density. [Quantitative theorem](lean/DensidadeDaPerda.lean) · [Global upper bound](lean/PerdaDeOrdemInversa.lean)

The proof also gives an explicit rate. If log N ≥ 9, put Q = ⌊√(log N)⌋. The number of k < N with Cₖ < 1+1/(Qk) is at most 10N/log(log N). This also bounds the number of k ≥ 3 with Cₖ = 1. All logarithms are natural. The estimate is informative for very large N. [Double-logarithmic bound](lean/ErroComDoisLogaritmos.lean)

## Two forced holes and a periodic competitor

Let m be k when k is odd, and k−1 when k is even. A witness that attains every maximum through 3k must omit k and k+m. Up to the second omission every intermediate position except k is forced by a free finite competitor. If q ≥ 3 divides m, the two forced holes have the same residue modulo q. Each of the q residue classes in [1,qk] is a k-term progression. Such a witness must therefore omit at least q+1 positions. [The first two omissions](lean/DuasAusenciasForcadas.lean) · [Collision count](lean/ObstrucaoPorDivisores.lean)

For a competing set of size qk−q, take s ≤ k coprime to every d from 1 to q and with (q+1)s > qk. Delete the multiples s,2s,…,qs in [1,qk]. When q < k, every k-term progression in that interval has step d ≤ q. Its first s terms traverse all residues modulo s, so the deletions hit it. The q disjoint progressions with step q also show that q deletions are necessary. For k ≥ (q+1)q!, choosing s = 1+q!⌊(k−1)/q!⌋ gives such a period. Consequently rₖ(qk)=qk−q on this range. If q also divides m, at least one cutoff n ≤ qk incurs a deficit and Cₖ ≥ 1+1/(qk). [Periodic construction](lean/IntervaloComQLacunas.lean) · [Exact count and divisor bound](lean/ObstrucaoPorDivisores.lean)

The one-interval hitting problem is equivalent to a mixed van der Waerden coloring, with one color for each omitted point. Landman, Robertson and Culver derived stronger one-interval thresholds in this setting. Their proof also uses coprime spacings. Here the two forced omissions come from requiring a single witness at earlier cutoffs. [Landman, Robertson and Culver, §3](https://arxiv.org/abs/math/0507019)

## Why the exceptional density tends to zero

Put F = Q! and B = (Q+1)F. If k ≥ B has a deficit factor below 1+1/(Qk), no prime p ≤ Q can divide both F and m. The prime 2 is already excluded by the oddness of m. The map k ↦ m has at most two preimages, so the number of exceptions below N is at most

    B + 2φ(F)(⌊N/F⌋+1).

Here φ denotes Euler's totient. An elementary harmonic estimate is sufficient: φ(Q!) H_Q ≤ 2Q!, where H_Q = 1+1/2+⋯+1/Q. For each d ≤ Q, count the residues coprime to F in complete intervals of length F/d to bound φ(F)/d by 2φ(F/d). Summing and using the divisor sum of φ proves the estimate. Since the harmonic sum diverges, the stated density conclusion follows. [Harmonic sieve](lean/CrivoHarmonicoFatorial.lean)

The contribution that appears distinctive is the combination of a single witness at every cutoff, an inverse-length loss off sets of arbitrarily small density, and a formal proof. Priority for these simultaneous statements has not been established. The prime-length obstruction also uses the classical digit description of the greedy p-Stanley sequence and Behrend's construction. Whether Cₖ > 1 at every single k ≥ 3 remains open in this work. The original fixed-k asymptotic problem remains open. [Prime result](https://github.com/igor9silva/open-math-agents/tree/ecc5fc9d1d30f929e89fc107bb7dc5dd5b75e392/research/erdos142/uniform-factor-and-prime-gap) · [Erdős #142](https://www.erdosproblems.com/142)

## Reproduction

Prepare formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1. The verifier checks source hashes, builds in an empty directory and independently replays the proof objects. [Manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
