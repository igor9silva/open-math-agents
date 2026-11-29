# One infinite witness for all interval lengths and decreasing weights

Fix k ≥ 3. Let rₖ(N) be the largest size of a subset of {1,…,N} avoiding every nonconstant arithmetic progression of length k. There exists an infinite k-progression-free set A of positive integers satisfying

    rₖ(N) ≤ 4 |A ∩ {1,…,N}|   for every N.

The quantifiers matter. A single set works for every cutoff and every nonnegative nonincreasing weight w. If Jₖ consists of the positive integers n at which rₖ(n) increases, then, for every k-progression-free competitor S and every finite cutoff N,

    Σ_{n∈S, 1≤n≤N} w(n) ≤ Σ_{n∈Jₖ, 1≤n≤N} w(n) ≤ 4 Σ_{n∈A, 1≤n≤N} w(n).

Thus the series on A converges precisely when the series on every k-progression-free set converges. This includes every fixed choice of w at once. The Lean series uses w(i+1) to index positive integers by i ≥ 0. [Weighted finite theorem](lean/EnvelopeDosSaltos.lean) · [Infinite series and sharpness](lean/CriterioPonderadoUniversal.lean)

## Construction and the constant

Start with 1. For each j ≥ 0 independently choose an extremizer in [1,3ʲ] and add its translate into (2·3ʲ,3ʲ⁺¹]. Any ordered three-term arithmetic progression in the union of the supporting intervals lies in one block. Consecutive triples of a longer progression overlap, so the assembled set preserves k-freeness even when individual blocks contain triples. [Separation proof](lean/BlocosTernariosLivres.lean)

Put L = 3ʲ and Bⱼ = 1 + Σ_{i<j} rₖ(3ⁱ). The assembled set has exactly Bⱼ points up to 2L. Interval subadditivity gives rₖ(L) ≤ 2Bⱼ. If x + y = L−1, the complementary ternary digits give rₖ(x)+rₖ(y)+2 ≤ 2Bⱼ. For a prefix inside the next block, let p be the number of points from the new extremizer in its first u positions. Removing that prefix gives rₖ(L) ≤ p + rₖ(L−u). These two inequalities control the partly filled block and give the uniform factor four. Partial summation then transfers the prefix bound to every decreasing weight. [Complementary digit lemma](lean/UmaTestemunhaParaTodosOsIntervalos.lean) · [All-prefix bound](lean/FatorQuatroInfinito.lean) · [Partial summation](lean/TestemunhaPonderada.lean)

For each fixed k, each 0 ≤ c < 4, and arbitrarily large j, the same construction has rₖ(2·3ʲ) > cBⱼ. Otherwise, writing uⱼ = rₖ(3ʲ) gives uⱼ₊₁ ≤ uⱼ+cBⱼ and Bⱼ₊₁ = Bⱼ+uⱼ. These inequalities force exponential growth with base below 3, contradicting Behrend's lower bound in Mathlib. This sharpness result quantifies over the displayed construction. The best factor over all infinite witnesses is a separate question. [Sharpness proof](lean/NitidezDaTestemunha.lean) · [Behrend comparison](lean/NenhumaMajoranteGeometrica.lean)

## Prior work and scope

Moser constructed an infinite three-term-progression-free set attaining the Behrend scale. Hunter discussed gluing finite constructions on geometric scales. Gerver used separated sets in the study of reciprocal sums. During this marathon, the project's R40 reduction already glued quaternary extremizers and bounded a sum of extremal densities using one reciprocal series. These are precedents for the construction. The claims verified here concern the actual finite optimum at every cutoff, all decreasing weights with one witness, and the sharp constant of the displayed assembly. We make no priority claim. The asymptotic determination asked for in Erdős #142 remains open. [Moser, 1953](https://doi.org/10.4153/CJM-1953-027-0) · [Hunter, 2023](https://mathoverflow.net/questions/440627/infinite-constructions-in-additive-combinatorics) · [Gerver, 1977](https://paperzz.com/doc/9125569/the-sum-of-the-reciprocals-of-a-set-of-integers-with) · [Project's quaternary construction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R40.H3.R1.lean) · [Original question](https://www.erdosproblems.com/142)

## Reproduction

Use the formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1 and its pinned Mathlib. Run the following command from the extracted directory. It verifies the source hashes, compiles in a fresh directory and replays each proof with leanchecker. The pinned community sources include interval extremizers and subadditivity. [Source hashes and credits](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
