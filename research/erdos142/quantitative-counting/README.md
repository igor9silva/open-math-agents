# Counting progression-free sets beyond the leading exponent

This collection contains three independently checkable refinements for fixed k ≥ 3. The same source manifest serves all endpoints. The first result formalizes the quantitative harmonic mean in the earlier manuscript of Pollard and OpenAI Codex. The second proves a comparison criterion at two specified scales, with an explicit power budget for the exceptional fingerprints. The third controls the cardinality distribution, including nonconstant positive activities. [Earlier manuscript](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex) · [Original problem proposal](https://github.com/lefttosolve2/open-math-agents/pull/104634)

## Harmonic mean

Let rₖ(n) be the maximum size of a k-progression-free subset of [1,n], Iₖ(n) the number of such subsets and Eₖ(n) = log₂ Iₖ(n)/rₖ(n) − 1 for n ≥ 1. Fix k ≥ 3 and a nonnegative integer t with 2ᵗ < k, and write α = 1/(t+1). For every X ≥ 4 the Lean kernel verifies

    0 ≤ (1/log X) Σ_{1≤n≤X} Eₖ(n)/n ≤ Cₖ,ₜ (1+log log X) (log X)^(α−1).

The underlying pointwise and translated bounds also hold. On 2ˢ ≤ n < 2ˢ⁺ᴹ, the sum of Eₖ(n)/n is at most Cₖ,ₜ (1+⌊log₂(S+M+1)⌋)(1+Mᵅ). All constants are independent of the starting scale S and of M. Taking t = 1 covers k = 3 and 4. [All integer cutoffs](lean/TaxaDaMediaHarmonica.lean) · [Translated intervals](lean/MediaHarmonicaDeRankin.lean) · [Pointwise estimate](lean/PerdaMediaPontual.lean)

Jordan Pollard and OpenAI Codex stated this quantitative mean estimate before the marathon in their 27 November 2026 manuscript. This package provides a checked derivation through a two-stage container argument, ordinary prime grids, witeg4's translated Rankin estimates and a signed telescoping sum. The result concerns the counting problem of Cameron and Erdős. The asymptotic formula for the extremal number in Erdős #142 and the sharp counting formula at every single length remain open. [Original manuscript](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex) · [Pollard and Codex on Diderot](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) · [Rankin windows](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/RankinWindows.lean) · [Morris, Ortega and Rué](https://arxiv.org/html/2607.17746v1#S7)

## Comparison at specified scales

Let R = rₖ(n) be the maximum cardinality of a subset of [n] with no nonconstant arithmetic progression of length k. Write ρₖ(n) = rₖ(n)/n and let Iₖ(n) count all such subsets. Fix k ≥ 3.

### The pointwise result

Choose any sequence of positive pairs (nᵢ,mᵢ) such that nᵢ tends to infinity, mᵢ log(nᵢ)/nᵢ tends to zero, and ρₖ(mᵢ)/ρₖ(nᵢ) tends to 1. Then log₂ Iₖ(nᵢ)/rₖ(nᵢ) tends to 1. The density assumption is needed only at the specified pairs. In particular one can take mᵢ about nᵢ/(log(nᵢ) ωᵢ) with any ωᵢ tending to infinity for which the integer lengths stay positive. [Formal theorem sharp_along](lean/ContagemEmSubsequencias.lean)

The finite statement gives the dependence on the precision without assuming any density regularity. For each 0 < η ≤ 1/2 there is C = C(k,η) > 0 such that, whenever C(1+⌊log₂ n⌋)m ≤ ηn, there is a family covering all the admissible subsets of [n]. Its log cardinality is at most ηrₖ(n) and each member has size at most (1+4η)nρₖ(m). Thus

    1 ≤ log₂ Iₖ(n)/rₖ(n) ≤ 2η + (1+4η)ρₖ(m)/ρₖ(n).

Here both lengths are positive. The additive term uses natural logarithms for container counts and the elementary lower bound log 2 ≥ 1/2. [Finite comparison](lean/CriterioNaEscalaLogaritmica.lean) · [Counting from a covering family](lean/ReducaoDaContagemEmIntervalos.lean)

### Proof and its boundary

1. Apply the finite Campos–Samotij container theorem and count its fingerprints with their Bernoulli weights. A random affine map in a prime field with modulus between 2n and 4n bounds pair collisions exactly. A product of interval constructions bounds the cost of changing length. Iterating gives, at every n, a small initial family of containers whose sizes are bounded by a constant times rₖ(n), for each fixed target precision. This also formally gives the all-length bound log Iₖ(n) = Oₖ(rₖ(n)) proved by Morris, Ortega and Rué. [Weighted fingerprints](lean/EntropiaPeloPeso.lean) · [Modular sampling](lean/GradesAfinsSobrePrimos.lean) · [Iteration](lean/RecipientesEmTodosIntervalos.lean)
2. Refine once using *ordinary* arithmetic progressions with prime steps in (2ᵃ, 2²ᵃ]. Every point contributes the same number of incidences. A difference at most n has at most ⌊log base 2ᵃ of n⌋ distinct prime factors this large. Chebyshev's lower bound gives at least 2²ᵃ/(8a) candidate steps. The factor a cancels. The pair-to-single incidence ratio is at most 8⌊log₂ n⌋/2²ᵃ. Choosing 2²ᵃ of order C log n keeps both the collision loss and boundary error small. [Prime counts and pair incidence](lean/GradesDePrimosGrandes.lean) · [Fixed-precision grid](lean/GradeDePrecisaoFixa.lean)
3. The worst-case pair obstruction in this calculation is concrete. For *any* set of positive steps at most D, take two points separated by L = lcm(1,…,D). For each step p, at least m−L grid positions hitting the first also hit the second, when m ≥ L. If L < n and 2L ≤ m, some pair in [n] has conditional incidence at least 1/2 for every nonempty choice of steps. Chebyshev gives L ≤ exp((log 4+4)D). For D = o(log n) and m near n/log n, the fraction for this pair tends to 1. This obstruction concerns this worst-case pair estimate for ordinary translated grids. [Certified obstruction](lean/ObstrucaoAosPassosCurtos.lean)

### Relation to earlier work

The November 27 manuscript of Jordan Pollard and OpenAI Codex already proves the logarithmic-density-one sharp count and states an all-length criterion comparing n to ⌊n/(log n)²⁰ᵏ⌋. Its prime-grid inequality, modular refinement and digit product are used here. Our finite comparison permits a closer probe on a selected subsequence. Its proof gains the logarithm in the prime count by discarding the small primes. When smoothness is assumed at every integer, one can iterate comparisons at intermediate lengths. Merely changing one fixed power of log n to another therefore does not establish a different global regularity conjecture. We have not established the required smoothness at every n, the all-length Cameron–Erdős count, or an extremal asymptotic for Erdős #142. Historical priority for the sharper pointwise formulation is unverified. [Pollard and Codex, manuscript and appendix](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex) · [Morris, Ortega and Rué](https://arxiv.org/html/2607.17746v1#S7) · [Campos and Samotij, Theorem A](https://arxiv.org/html/2408.06617v2#S3) · [Erdős #142](https://www.erdosproblems.com/142)

## Size of a typical set

Fix an integer $k\ge3$. Write $R=r_k(n)$ for the greatest size of a subset of $[n]=\{1,\ldots,n\}$ having no nonconstant $k$-term arithmetic progression. Let $I_s$ count such subsets of size $s$, including the empty set at $s=0$.

On an explicit set of lengths of logarithmic density one, the number of sets at **every feasible size simultaneously** satisfies

$$
  0\le \log I_s-\log\binom Rs\le R E_k(n)\qquad(0\le s\le R),
  \qquad E_k(n)\longrightarrow0 .
$$

The logarithms are natural. This includes the endpoint $s=R$. The number of extremal sets is therefore $\exp(o(R))$ along these lengths. To recover the finite estimate, use $j=\lfloor\log_2 n\rfloor$, $Q=2^{1+\lfloor\log_{4096}j\rfloor}$ and $E_k(n)=(136k^2+4+8\log Q)/Q$. The good set is the one in [the density-one proof](https://github.com/igor9silva/open-math-agents/tree/ebcff47d2a099ca3a98bc31feb53cd581d3e335e/research/erdos142/typical-progression-free-counting). [Uniform coefficient theorem](lean/PerfilDeTamanhosTipicos.lean)

### Weights and probabilities

Assign weight $w^{|A|}$ to an admissible set $A$, where $w\ge0$, with weight one for the empty set. Denote the sum by $Z(w)$ and normalize the weights to obtain probabilities. A single estimate works for all $w$, even if $w$ is chosen separately at each $n$:

$$
 R\log(1+w)\le\log Z(w)\le R\big(\log(1+w)+E_k(n)\big).
$$

At each good length satisfying the eventual parameter bounds, with $p=w/(1+w)$ and $\varepsilon\ge0$,

$$
 \Pr_w\{\big||A|-pR\big|\ge\varepsilon R\}
 \le 2\exp\{R(E_k(n)-2\varepsilon^2)\}.
$$

For fixed positive $\varepsilon$ this is at most $2\exp(-\varepsilon^2R)$ eventually, uniformly over $w$. At $w=1$, this gives concentration around $R/2$ for a uniformly chosen progression-free subset. [Partition-function estimate](lean/RecipientesDeTamanhoExtremo.lean) · [Bernoulli log-moment estimate](lean/CaudaDeBernoulli.lean) · [Uniform exponential tail](lean/ConcentracaoDosTamanhos.lean)

### Why one error controls all sizes

The base theorem constructs a covering family with log cardinality at most $(136k^2+2)R/Q$ and member sizes at most $N=\lfloor(1+8/Q)R\rfloor$. Replace each member larger than $R$ by all its $R$-subsets. Every admissible set still lies in some member because its size is at most $R$. This refinement multiplies the number of containers by at most $\binom NR$. The binomial expansion with weight $1/Q$ gives $\log\binom NR\le R(2+8\log Q)/Q$. Each new container has at most $\binom Rs$ subsets of size $s$. One extremal set supplies that many admissible subsets. This proves the simultaneous bound and explains the endpoint. The containers themselves may contain progressions.

Summing weights over one new container gives at most $(1+w)^R$. Tilting the weights by $\exp(t|A|)$ bounds the upper tail, and tilting by $\exp(-t|A|)$ bounds the lower tail. The function $t\mapsto\log(1+w\exp t)$ has second derivative at most $1/4$. Taking $t=4\varepsilon$ gives the displayed exponent.

### Literature and scope

Pollard and OpenAI Codex already proved qualitative logarithmic-density-one counting for all fixed $k\ge3$, a stronger quantitative estimate for the harmonic mean, and exponential concentration for the uniform random set. Their appendix gives a separate bound on prescribed cardinalities at every interval length which is particularly effective when $s/R$ tends to zero. The estimates above are explicit consequences of small covering families at typical lengths. The contribution here is the formal proof of the uniform coefficient and activity statements and their finite bounds. Priority for these corollaries is unverified. Morris, Ortega and Rué give the earlier subsequence result and a constant-factor exponent at all lengths. The all-length sharp count and the extremal asymptotic in Erdős #142 remain open. [Pollard and Codex](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) · [Morris, Ortega and Rué](https://arxiv.org/html/2607.17746v1#S7) · [Campos and Samotij](https://arxiv.org/html/2408.06617v2#S3) · [Erdős 142](https://www.erdosproblems.com/142)

## Reproduction

The file modules.tsv pins the source and hash of every dependency. The checker builds all modules in a fresh directory and replays each proof with leanchecker. Use formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1 and the matching Mathlib.

    python3 verify.py /path/to/formal-conjectures
