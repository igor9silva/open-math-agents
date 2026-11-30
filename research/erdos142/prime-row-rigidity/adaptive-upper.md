# The first increase occurs at order p / ln p

For prime p let rₚ(N) be the largest size of a subset of {1,…,N} containing no arithmetic progression of length p and positive step. At w=p(p−1) its value is (p−1)². Write D(p) for the least positive j for which rₚ(w+j)>(p−1)². For all sufficiently large primes, the checked theorem gives

    p < 800 D(p) ln p,          D(p) ln p ≤ C p

with an absolute C. Equivalently D(p)=Θ(p/ln p) along primes tending to infinity. The Lean endpoint states the latter using mathlib's IsTheta and the filter of primes. The upper argument produces a set with one additional point. The lower argument applies to every progression-free set. The upper constant obtained here is very large. The theorem leaves open the limit, if any, of D(p)ln(p)/p. For fixed progression length k and N tending to infinity, the asymptotic formula asked for in Erdős #142 remains open. [Lean endpoint](lean/OrdemDaEsperaNosPrimos.lean) · [Lower bound and its numerical onset](prime-over-log.md) · [Status of #142](https://lefttosolve.com/p/Erdos142.erdos_142)

555tery proposed the adaptive divisibility construction in research log 9 and the unrestricted lower bound in log 11. This package gives a complete Lean formalization of both orders. The finite cover below uses elementary Chebyshev bounds and a fourth power of the least common multiple. Its reciprocal count allows a prime to occur several times. In log 18, 555tery proposes an upper coefficient below 6.826 using sharper prime-distribution and matching estimates. We have not verified that numerical coefficient here. [Upper-bound construction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649) · [Lower-bound construction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925) · [Sharper coefficient proposal](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264911778)

## Covering the possible steps

Set L=⌊log₂p⌋+1 and y=⌊L/2048⌋. The aim is to assign to each step 2≤d<p a nonzero multiple g(d) modulo p. A single site can block progressions of several steps with the same label g(d). We need both few labels and a bound on the quotient g(d)/d.

Let A=lcm(1,…,y)⁴. Its logarithm is bounded using Chebyshev's ψ function, giving A≤2^⌊L/64⌋. For each prime q≤y put e=⌊log_q y⌋. If q remains a factor of d/gcd(d,A), then q^(4e+1) divides d. This power exceeds y². Counting multiples and summing over at most y primes shows that at most (p−1)/y steps can have this problem. Give each such step its own label. Every prime remaining in an ordinary step is greater than y. [Small primes and exceptions](lean/PequenosFatoresDosPassos.lean) · [Assembly of the labels](lean/RotulosDosPassos.lean)

Suppose the remaining part has k prime factors, counted with multiplicity. In shell 2ʰ≤q<2^(h+1) order the primes and split them into consecutive groups of size at most max(1,⌊L/(64k(h+1))⌋). Use the least prime in each group to identify it, and replace q by the product of its entire group. Multiplying these replacements and the factor A gives the label g(d). The resulting quotient is at most Q=2^(2⌊L/64⌋), and p divides none of the factors. This construction also covers the case where the remaining part is 1. [Group size and stretch](lean/VolumeDosGruposDiadicos.lean) · [Divisibility of actual labels](lean/RotulosDosPassos.lean)

## Why there are O(p/L) labels

For k fixed, write P for the set of group representatives across the shells. Two bounds suffice. At most 10240kX/L representatives lie below or at X, and the sum of their reciprocals over P is at most 5120+8(1+ln k). Both follow by summing finite Chebyshev estimates, with the second sum split at shell ⌊L/k⌋. [Counting representatives](lean/DensidadeDosRepresentantes.lean) · [Reciprocal bound](lean/SomaDosRepresentantes.lean)

For k=n+1, record the multiplicities e of n representatives and leave one representative to be specified. Write M for the product of the n recorded representatives. The remaining representative is at most p/M. Its number of choices is therefore at most 10240kp/(LM). The finite product of geometric sums gives

    2ⁿ ∑ₑ 1/M ≤ exp(4 ∑ᵣ∈P 1/r),

where the sum is over all exponent vectors with total n. It follows that the number of labels contributed by this class, multiplied by L, is at most 10240 exp(20512) p (n+1)³³/2ⁿ. The series over n converges. Adding the exceptional labels and the label A proves the required absolute bound L·|{g(d)}|≤c p. This is an upper count throughout, so different encodings may have the same label. [Finite geometric estimate](lean/MassaDosMulticonjuntos.lean) · [Unrecorded factor and class count](lean/ContagemPorUltimoRepresentante.lean) · [Full cover](lean/CoberturaDeTodosOsRotulos.lean) · [Summed count](lean/NumeroDeGruposAdaptativos.lean)

## Fitting the labels into an interval

Let R=⌊L/(16c)⌋. For all sufficiently large p, R≥4 and 16R times the number of labels is at most p. Take j=⌊p/R⌋ and h=⌊p/(4Q)⌋. The finite incidence argument for assigning the labels requires 16R(3+256RQ⁴)≤p. This follows from 128L²≤√p and 64Q⁴≤√p. The construction then produces an increase by offset j. These inequalities give D(p)L≤32cp and hence D(p)ln p≤32cp. Combined with the unrestricted lower bound they yield the stated order. [Incidence criterion](lean/CriterioDeAgrupamentoAdaptativo.lean) · [Budget for unused labels](lean/EncaixeDosGruposAdaptativos.lean) · [Stretch and square-root estimates](lean/MargemDoAgrupamentoAdaptativo.lean) · [Two-sided theorem](lean/OrdemDaEsperaNosPrimos.lean)

The endpoint and the constituent modules were compiled in the pinned Lean environment and replayed by leanchecker. The final theorem reports only propext, Classical.choice and Quot.sound. The package manifest records the sources and the verifier can rebuild them starting from the pinned dependencies. [Replay instructions](README.md) · [Manifest](modules.tsv)
