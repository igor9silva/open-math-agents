# A single infinite set can approach the finite optimum uniformly as the forbidden length grows

Let rₖ(N) be the maximum size of a k-term-progression-free subset of {1,…,N}. For each integer p ≥ 1 and each k ≥ 8p−1, there exists an infinite k-progression-free set A of positive integers such that

    p · rₖ(N) ≤ (p+1) · |A ∩ {1,…,N}|   for every N.

For example, one set captures at least half of the optimum at every length when k ≥ 7, two thirds when k ≥ 15, and three quarters when k ≥ 23. For every desired relative accuracy the conclusion holds at every finite cutoff for all sufficiently large forbidden lengths. Different k may use different sets. All results use the actual interval extremal function. [Main Lean theorem](lean/AproximacaoUniformeEmK.lean) · [Original problem](https://www.erdosproblems.com/142)

## Proof

Write b = 2(2p−1) and start with the interval [1,b+1]. For each L = 2ʲ, choose any extremizer in [1,bL]. Translate it into ((b+2)L,2(b+1)L]. The preceding blocks end at (b+1)L. An arithmetic progression crossing the intervening gap has step at least L+1. A k-term progression of that step starting at a positive integer finishes beyond the last available point, since k−1 ≥ 2(b+1). All terms of any putative progression must therefore lie in one block, which is impossible. [Proof of global progression-freeness](lean/BlocosComLacunas.lean)

The number of chosen points at (b+1)2ʲ is Bⱼ = b+1 + Σ_{i<j} rₖ(b2ⁱ). Interval subadditivity implies rₖ(bL) ≤ Bⱼ. If x+y+1=bL, repeatedly dividing the containing length by two gives rₖ(x)+rₖ(y)+2 ≤ Bⱼ. For a cutoff inside the new block, if its first u positions contain z chosen points, then rₖ(bL) ≤ z + rₖ(bL−u). Combining the inequalities shows that at any cutoff in this epoch the deficit relative to the true optimum is at most rₖ(2L). [Complementary intervals](lean/PerfilComLacunas.lean) · [Prefix deficit](lean/AproximacaoUniformeEmK.lean)

The product bound rₖ(p)rₖ(2L) ≤ rₖ((2p−1)2L) and the identity rₖ(p)=p give p rₖ(2L) ≤ rₖ(bL) ≤ Bⱼ. The chosen set already has at least Bⱼ points at the cutoff. This absorbs the deficit and proves the displayed inequality. The formalization imports the interval product proved by witeg4. [Pinned product proof](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/Erdos142Product.lean)

## All decreasing weights

Let Jₖ contain the positive integers at which rₖ increases. For every nonnegative decreasing weight w, each prefix, and every k-free competitor S, the sum of w over S in that prefix is at most its sum over Jₖ. The latter is at most (p+1)/p times the sum over the same witness A. The set is chosen before the weight or cutoff. The proof is finite summation by parts. [Weighted theorem](lean/PesosParaProgressoesLongas.lean)

## The case k ≥ 4

Another placement uses the intervals (3·2ʲ,4·2ʲ] and gives rₖ(N) ≤ 3|A∩[1,N]| for every k ≥ 4, including k = 4. Any four-term progression in the supporting intervals lies in a single block. At each fixed k this construction has arbitrarily large gap endpoints where the ratio is arbitrarily close to three. The proof uses an explicit recurrence and Behrend's lower bound. The ternary placement works already at k = 3 and gives factor four, sharp for that placement. The optimum over all infinite sets at a specified k remains undetermined here. [Factor three](lean/FatorTresInfinito.lean) · [Sharpness for the dyadic construction](lean/NitidezDiadica.lean) · [Ternary weighted result](https://github.com/igor9silva/open-math-agents/tree/74f728d936e798d8a851339bae3905f79e586a1f/research/erdos142/simultaneous-infinite-witness)

## Prior work and reproduction

Moser and Hunter studied passage from finite constructions to a dense infinite progression-free set. The project's own quaternary construction glues extremizers to bound reciprocal sums. Our contribution is the Lean proof of these uniform multiplicative bounds against the true finite optimum. Priority for the quantitative statements has not been established. They give no asymptotic formula for rₖ at fixed k. [Moser](https://doi.org/10.4153/CJM-1953-027-0) · [Hunter](https://mathoverflow.net/questions/440627/infinite-constructions-in-additive-combinatorics) · [R40 quaternary construction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R40.H3.R1.lean)

Run the following command from the extracted directory with a prepared formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Lean 4.33.1. The verifier checks all source hashes, builds in an empty directory and replays each proof using leanchecker. [Dependency manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
