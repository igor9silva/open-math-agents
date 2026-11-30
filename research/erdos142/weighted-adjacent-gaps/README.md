# Exceptional gaps between successive progression lengths have finite reciprocal weight

Write rₖ(n) for the largest number of points in [1,n] containing no positive-step k-term arithmetic progression. Let w₂(k;c) be the first length at which c−1 singleton colors cannot meet every such progression. Fix k≥3 and a positive integer M. The exceptional positions are those at which the increase from k to k+1 is smaller than M. We consider both quantities

    rₖ₊₁(n) − rₖ(n),           w₂(k+1;c+a) − w₂(k;c),  a≥0.

For k=3, the sum of 1/n over the positive exceptional positions is finite for each gap. The same holds in every translation, with a common bound even when a varies. More precisely, write n=B+i with i≥0 and use weights 1/(i+1). The contribution from i≥T tends to zero uniformly in B and a. Every subset of positive offsets having divergent reciprocal sum still has divergent reciprocal sum after retaining only offsets where **both** gaps are at least M. The finiteness conclusion uses the known three-term reciprocal-sum theorem described below. The argument also gives all fixed lengths k from the quantitative density input in the 2026 all-lengths preprint. The asymptotic formula in Erdős #142 remains open. [Erdős #142](https://www.erdosproblems.com/142) · [Bloom and Sisask](https://arxiv.org/abs/2007.03528) · [2026 all-lengths theorem, mathematical statement](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)

## The general theorem checked in Lean

Choose any nonnegative decreasing weight w on the natural numbers. Assume that every k-term-progression-free set of positive integers has a convergent sum of these weights. Lean proves a common finite upper bound on the total exceptional weight in every translated length or color sequence. When w tends to zero, it also proves uniform convergence of the tails. Finally, the exceptional offsets for the two gaps together can be discarded from any divergent w-weighted series of offsets while preserving divergence. Coordinates start at 1, so a gap sampled at B+i carries weight w(i+1). [Finite and infinite weighted estimates](lean/PesoDasDiferencasPequenas.lean) · [Uniform tails and simultaneous divergence](lean/CaudasUniformesDasDiferencas.lean)

Choose t such that rₖ₊₁(t)≥M, and define Jₖ to contain exactly the positive n at which rₖ(n)>rₖ(n−1). For every X, the number of elements of Jₖ in [1,X] is rₖ(X). Earlier finite window estimates bound the number of exceptions by 2t(1+rₖ(X)) for lengths and by 2t(1+rₖ(kX)) for colors. Subadditivity gives rₖ(kX)≤k rₖ(X). For each translated exceptional set E in positive offset coordinates, summation by parts gives

    ∑_{1≤i≤X, i∈E} w(i)  ≤  4tk ∑_{1≤i≤X, i∈Jₖ} w(i).

The constant works for every X, B and a, and the infinite jump sum on the right depends only on k and w. An earlier construction of one infinite k-term-progression-free set controls the weighted jump series simultaneously for every decreasing weight. Thus the hypothesis on progression-free sets makes the right-hand side finite. For tails use the translated weight w(T+i). Its jump sum tends to zero by dominated convergence. Adding the two finite exceptional series proves the assertion about simultaneous large gaps in any divergent sample. [Window counting](lean/JanelasEntreComprimentos.lean) · [Jump set and weighted criterion](lean/CriterioPonderadoUniversal.lean)

## Quantitative consequences and sources

The analytic input at k=3 follows already from the 2020 bound of Bloom and Sisask. Their later 1/9 exponent suffices for every fixed logarithmic power times the harmonic weight, by decomposition into dyadic intervals. Apply the comparison with an eventually equal decreasing weight if a finite initial segment needs adjustment. The same dyadic implication applies separately for every fixed k to the stretched-exponential density estimate stated in the September 2026 preprint. The present Lean endpoint takes summability as an explicit hypothesis. The published estimates supply that hypothesis in these applications. [Bloom–Sisask's later estimate](https://arxiv.org/abs/2309.02353) · [All-lengths theorem and dyadic deduction](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)

There is a sharper explicit application of the finite estimate from the previous contribution. Put L(X)=(log X)^(1/6)/log log X. Raghavan proves r₃(N)≤N exp(−c L(N)) for sufficiently large N. Hence for some c₁,c₂,C>0, every interval of X endpoints has at most C X exp(−c₁ L(X)) places where r₄(n)−r₃(n)<exp(c₂ L(X)²). The same conclusion holds for the color gaps uniformly in the shift a. Indeed Q=X/(1+r₃(3X)) has log Q bounded below by a positive multiple of L(X). In the previous finite theorem take the largest q with 2^(9q+3)≤Q. The exceptional fraction is at most 2^(−q), and the gap threshold is 2^(q²−8q−1). This last asymptotic deduction uses Raghavan's preprint as external input. [Raghavan, Improved Bounds for 3-Progressions](https://arxiv.org/abs/2603.27045) · [Finite quantitative theorem and proof](https://github.com/igor9silva/open-math-agents/blob/3bbc477e615ba90a7e80074a34efc8529147d84b/research/erdos142/prime-row-rigidity/uniform-gaps.md)

The result concerns the consecutive-length comparisons appearing in Conjecture 4.3 of Maran, Reddy, Sharma and Tripathi. The proof builds on the earlier Left to Solve contributions linked above. The constructions use the extremal-function and progression lemmas of Connor Anderson and the product and subadditivity lemmas of witeg4, with the original source digests preserved in the manifest. Historical priority for the weighted exception statement remains open. [Maran et al., p. 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16) · [Original project discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7265439772)

## Reproduction

With the pinned formal-conjectures checkout and Lean toolchain described by the manifest verifier, run

    python3 verify.py /path/to/formal-conjectures

The script checks each source digest, compiles the import closure and independently replays the modules with leanchecker.
