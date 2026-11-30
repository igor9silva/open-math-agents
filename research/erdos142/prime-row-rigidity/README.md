# Fixed offsets in prime rows of the mixed van der Waerden table

Let rₚ(N) be the largest size of a subset of {1,…,N} containing no positive-step arithmetic progression of length p. For a prime p put w=p(p−1), b=(p−1)², and let F(p) be the first n≥w with rₚ(n)>b. [Background on the extremal function](https://www.erdosproblems.com/142) · [Mixed-number equivalence](lean/MaranEquivaleAoPlato.lean)

**Two extra colors.** We submit a computer-assisted proof of w₂(p;p+2)=p(p−1)+3 for every prime p>3, Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi (2018). The proof uses a uniform argument for p≥256, two short divisor and trace checks below 256, and exhaustive interval searches at the ten primes 5 through 37. The complete statement is offered for independent review. Lean and leanchecker verify the equality for every prime p≥29 and at 5,7,11,13,23. The primes 17,19 are covered by two independent exhaustive programs. At 29,31,37 the short proof uses a cheap 13-row window and a local two-distance obstruction. At 11 the kernel checks an explicit tree of progressions. [Uniform theorem](lean/MaranDesdeVinteNove.lean) · [Exact value at 11](lean/MaranOnze.lean) · [Exact value at 13](lean/MaranTreze.lean) · [Exact value at 23](lean/MaranVinteTres.lean) · [Full all-primes argument](all-primes.md) · [Finite verification](frontier_check.py) · [Original source, page 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

**First extra point.** Put D(p)=F(p)−w and λ=⌊log₂p⌋+1. For every prime p≥2¹⁹² with 66λ≥2⁴⁰, Lean and leanchecker prove p<800D(p)ln p. This gives the unrestricted lower bound D(p)=Ω(p/log p) proposed by 555tery. A finite inequality holds already at p≥2¹⁹². The proof combines the polynomial-prefix step with a half-grid count. The matching upper bound is also verified. An adaptive grouping of the prime factors gives O(p/log p) distinct labels for progression steps. The incidence construction turns them into one additional point. The combined Lean theorem gives D(p)=Θ(p/ln p) along primes. [Two-sided theorem and upper proof](adaptive-upper.md) · [Verified logarithmic lower bound](prime-over-log.md) · [Earlier two-thirds bound](two-thirds-and-global-transfer.md) · [Original discussion](https://github.com/lefttosolve2/open-math-agents/pull/116939)

**Consecutive lengths.** Both upper estimates of Conjecture 4.3 in the same 2018 paper fail at k=3 and c=4. The values are already in the authors' table. For k=3 the two gaps exceed every fixed constant on a set of color counts of natural density one, by a new argument combining an appended set with the formalized Roth theorem. The general theorem transfers the density-zero result for any k. [Counterexamples, density proof and sources](adjacent-gaps.md)

**Several extra points.** With the same L=⌊log₂p⌋+1, there are absolute constants C and P such that every prime p≥P, every k≥p and every 0≤j<p satisfy rₖ((k−1)p+j)≥(k−1)(p−1)+⌊jL/(Cp)⌋. A fixed positive fraction of the extra row gains at least a constant times log p. [Construction and mixed-number consequences](many-gains.md)

**Local extremizers.** We also obtained an exact local test and a nonaffine extremizer as soon as lcm(1,…,L)<p. [Prefix induction, value-set theorem and local extremizers](prefix-continuation.md)

**Collaboration with 555tery.** Lean now checks the logarithmic Newton-degree bound, the finite prime-product criterion for an affine run, an adaptive matching theorem allowing repeated residues, and the budget for one restored multiple. A subsequent elementary Chebyshev count supplies the full adaptive-cover estimate for the asymptotic order. [Statements and proofs](newton-and-adaptive.md)

### Polynomial proof

1. Suppose rₚ(w+j)>b. Its complement H can be chosen to meet every p-term progression with |H|≤p+j−2. Each of the first p−1 rows, of width p, contains a hole. Hence at most j−1 rows contain more than one. Write A=⌊(p−1)/j⌋. One of the first j disjoint blocks of A rows consists entirely of singleton rows. Consider its maximal run of singleton rows. When A≥8(⌊√p⌋+j+2), the entire run has one common hole column c, by §2 below with t=⌊√p⌋+1. [Long-run lemma](lean/LinhasDeUmaUnicaAusencia.lean)

2. Let C be all sites in column c through w+j, X=C∖H and U=H∖C. Some x in C is retained, since omitting the entire column and also hitting the length-p progressions of step p in the first j columns would cost at least p+j−1 holes. Set m=|X|, n=|U|. For each d=1,…,A the band of holes has a site z in each residue modulo d, since p and d are coprime. Fix one reference z per residue. For each x∈X of that residue, take the p-term progression of step d starting at x when x<z and ending at x when x>z. Distinct sites of C in the same residue are at least pd apart. These progressions fit between x and z, exclude z, and have x as their only site of C. They are pairwise disjoint, by spacing on each side and separation at the common reference. Each therefore contains its own member of U congruent to x modulo d. In particular m≤n, and h=n−m=|H|−|C|≤j−1. [Retained site](lean/AusenciasPorLinha.lean) · [Simultaneous residue matching](lean/EmparelhamentoDeAusencias.lean)

3. Form Pₛ(T)=∏ₛ(T−s) for a set of sites S. Let R be the remainder of Pᵤ upon monic division by Pₓ over the integers. In (ℤ/dℤ)[T], the matching makes every factor of Pₓ cancel against a distinct matching factor of Pᵤ. Monic division commutes with reduction, so every coefficient of R is divisible by M=lcm(1,…,A). This also covers composite d. For every x∈X, R(x)=Pᵤ(x)≠0, so R is nonzero. [Lean proof of coefficient divisibility](lean/RestoDaColuna.lean)

4. Partition X into ordered groups. In a run of singleton rows, the columns of their holes are nonincreasing (§1). The rows with hole to the right of c form a prefix; those with hole to the left form a suffix. In each such part the sites of X occupy consecutive rows. Rows with their hole at c contain no site of X. The selected constant run contributes no groups and there are at most j−1 other runs. Each exceptional row and the final row contributes at most one further group. Thus the number g of nonempty groups satisfies g≤2(j−1)+(j−1)+1=3j−2. Between each pair of consecutive sites of X in the same group there is exactly one member of U. It is the first row’s hole when both holes are right of c, and the second row’s hole when both are left of c. Therefore R takes opposite signs at the endpoints, as does Pᵤ. The intermediate value theorem gives a distinct real root in each of these m−g disjoint open intervals. In particular m−g≤deg R<m, and v=n−deg R≤h+g≤4j−3.

5. Put V=2p³. Both m and n are at most 2p and all sites are at most p². In a product of s linear factors of this kind, the coefficient k positions below its leading term has absolute value at most Vᵏ. Indeed it is a sum of at most sᵏ products of k sites. In round i of monic division, starting at i=0, eliminate degree n−i by subtracting the current coefficient there times T^(h−i)Pₓ. Before the round each coefficient k positions below the original top has magnitude at most 2ⁱVᵏ. For k≥i the subtracted term has magnitude at most 2ⁱVⁱV^(k−i), and for k<i it is zero. The bound doubles in each of the h+1 rounds. Hence the nonzero leading coefficient of R is at most 2ʲ(2p³)^(4j−3) in magnitude. Since M divides it and 2ᴬ≤(A+1)M by the binomial inequality, we have
       
       2ᴬ ≤ (p+1) · 2ʲ · (2p³)^(4j−3),
       A ≤ L+j+(1+3L)(4j−3).

   For a prime p, p+1≤2ᴸ. Since p≤j(A+1), the displayed bound implies p≤19j²L. If A is shorter than the required band length, then p≤j(A+1)≤8j(⌊√p⌋+j+2). For j≤√p this is at most 32j√p; j>√p already implies p<j². Thus any increase requires p≤1024j²L. The nonmultiples of p in [1,w] attain b, giving equality under the theorem’s strict inequality. [Binomial inequality in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L315-L327)

6. For j=3 and p≥1024 put u=⌊√p⌋≥32. Since u²≥24u+121, A=⌊(p−1)/3⌋≥8(u+5). The bound from step 5 now reads A≤28L+12, hence p≤84L+39. But 2ᵏ>84(k+1)+39 for every k≥10, by checking k=10 and doubling; take k=⌊log₂ p⌋. This proves the claimed cutoff. The exact polynomial and combinatorial [audit](audit_remainder.py) checks 3,578 disjoint polynomial input pairs, 102 residue matchings from small affordable transversals, and both numerical inequalities at each integer from 1,024 through 49,999.

### Stronger effective result from least common multiples

Put ℓ=⌊log₂ p⌋, L=ℓ+1 and B=⌊log₂ L⌋+1. If h is a nonnegative integer with 2(h+1)(10+B) ≤ ℓ, then

    rₚ(w+j) = b  for every 1 ≤ j ≤ 2ʰ.

In particular the waiting time F(p)−w exceeds 2^(⌊ℓ/(2(10+B))⌋−1) whenever ℓ ≥ 2(10+B). It grows faster than every fixed power of log p. The case h=2 yields Conjecture 4.2 for every prime p ≥ 2^102. Both the explicit inequality and the superpolylogarithmic consequence have full Lean proofs. This strengthens the simpler divisor-count proof in §§1–5. The upper construction gives F(p)−w=o(p). The new first-retained-site argument above improves these quantitative results. [Quantitative proof](lean/PlatoPorDivisaoBalanceada.lean) · [Effective waiting time and comparison with powers of the logarithm](lean/EsperaMaiorQueTodoPolilog.lean) · [Earlier upper construction](https://github.com/igor9silva/open-math-agents/tree/5d69175e7bb3567f2906c3c437d5029ce904b7a9/research/erdos142/sublinear-prime-offset)

For the stronger lower estimate, if each d in [1,m] divides at least one member of a set of f positive integers bounded by 2p², their product is divisible by lcm(1,…,m). Every binomial coefficient in row m divides that lcm, hence 2ᵐ ≤ (m+1)lcm(1,…,m). For m<p, this gives m ≤ L+(2L+1)f. In §3 include the smaller steps individually and the differences corresponding to the two possible signs for every short shift. With s=e+J the family has at most 4(s+3)+2(s+1) entries. In §4 use the distances from the retained point x to the holes outside its column. Together these replace the maximum divisor count T by a quantity of order log p in both estimates. [LCM charges](lean/CustoPeloMinimoMultiplo.lean) · [Binomial inequality in the pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L315-L327)

Split the exceptional rows at a median. Each subinterval has a preferred column; temporarily fill the missing positions of the preferred column on each side. This costs at most the sum of the two deficits. With different columns, the two-band inequality now bounds the shorter side; with identical columns the deficits add. Each merge costs a factor at most 16(8(2L+2)+1), including both children. If j ≤ 2ʰ then h levels suffice. The leaf cost is O(√p+j). An affordable transversal with j≤√p+1 therefore implies p ≤ (1024L)^(2(h+1)). Under the displayed condition on h the opposite strict inequality holds. [Balanced induction](lean/DivisaoBalanceadaDasLinhas.lean)

The residue-line search also excludes a transversal of size 32 at (p,N)=(31,933) and size 38 at (37,1335), so w₂(31;33)=933 and w₂(37;39)=1335. These two finite upper bounds currently come from the C++ search. To reproduce them with the [published search program](https://github.com/igor9silva/open-math-agents/blob/34ee3c5e29dc9f453b6fea90483347e432225fc5/research/erdos142/prime-first-horizons/ray_search.cpp), run `./ray_search 31 933 32` and `./ray_search 37 1335 38`. At p=41 the same search exhausts budget 42 in [1,1643], giving w₂(41;43)=1643 (run `./ray_search 41 1643 42`). The small cases 5 through 29 and their verification status are described in the earlier finite package.

### 1. Rows and residues

Take integers 1≤j<p and N=w+j. The nonmultiples of p through w give b progression-free sites. Suppose rₚ(N)>b. The omitted sites form a set H that meets every p-term progression, with |H|≤N−b−1=p+j−2. Split the first w sites into p−1 full rows of length p. Every row contains a hole. Thus the total excess over one hole per row, including all holes in the final partial row, is at most j−1. There are at most j−1 exceptional full rows with more than one hole, separating at most j runs of consecutive full rows having exactly one hole each. In the following estimates j can depend on p.

For every 1≤d<p, any interval of pd consecutive sites inside [1,N] must contain a hole in every class modulo d. Each class includes p terms of a progression of step d. In particular the whole set H meets every class modulo d, since pd≤w.

Within a run of singleton rows use local row indices i and write bᵢ∈[1,p] for the column of its hole. These columns are nonincreasing, since a gap greater than p between consecutive holes leaves p consecutive sites uncovered. For any i<i+d in the run, the d rows beginning at i and the d rows beginning at i+1 each contain exactly d holes covering every class modulo d. The d−1 common holes take distinct residues in each block. The removed and added holes must have the same residue. Their row coordinates differ by dp, hence

    d divides bᵢ − bᵢ₊d.

### 2. Long runs use a single column

Put t=⌈√p⌉. Any run of length L≥8(t+j+1) has a common column. Indeed, number its rows 0 through L−1. Among the first t+1 adjacent drops there is one, q=bᵤ−bᵤ₊₁, with q≤t, since the total drop is less than p≤t². Here u≤t. For v≥u+2t+2 put d=v−u. The divisibilities supply nonnegative integers s and l with bᵤ−bᵥ=ds and bᵤ₊₁−bᵥ=(d−1)l. We have l≤p/(d−1)≤t, and q−l=d(s−l). Since |q−l|≤t<d, both slopes equal q. All the holes from row u+2t+2 to the end therefore have constant spacing p−q.

If q>0 this spacing lies between 1 and p−1. The entire run tail lies in one residue modulo p−q, yet H must meet all p−q residue classes. It follows that this tail has at most |H|−(p−q)+1 ≤ q+j−1 sites, less than its length L−u−2t−2. Thus q=0 and the tail has a common column B. The last two holes are in B. For each earlier index i outside the tail, the two consecutive integers L−2−i and L−1−i both divide |bᵢ−B| by §1. Each is at least t+1, and their product is greater than p. Being coprime, their product divides |bᵢ−B|<p, forcing bᵢ=B.

### 3. Adjacent long runs of different columns cannot both be large

Let T=max{τ(n):1≤n≤2p²}, where τ counts positive divisors. Consider two surviving constant runs of lengths A and B, separated by e full rows. Suppose their columns differ by a signed integer Δ, 0<|Δ|<p. For every integer d with

    4(e+j+2) ≤ d ≤ min(A,B),

take d full rows comprising the e intermediate rows and, on either side, L=⌊(d−e)/2⌋ rows from the left run and d−e−L from the right. Since d≤p−1 and p is prime, multiplication by p is invertible modulo d. Translate and rescale the hole residues so that those from the left are I=[0,L) modulo d. Those from the right are [L+e,d)+α, where pα≡Δ modulo d. The block must cover all d residues. It has at most d+j−1 holes, so the two displayed sets, each internally distinct, overlap in at most j−1 residues.

Replacing [L+e,d) by the entire complement of I adds at most e residues. For the representative 0≤α<d,

    |I ∩ (Iᶜ+α)| = min(α,d−α,L,d−L).

Indeed the overlap is unchanged on replacing α by d−α, and on replacing I with its complement. After these two symmetries take α,L≤d/2; the overlap is then min(α,L). Both L and d−L exceed e+j−1 by the choice of d. It follows that d divides pz−Δ for some integer z with |z|≤e+j−1. None of these integers is zero. Whenever the displayed range of d is nonempty we have e+j−1<p, so their absolute values are at most 2p². There are at most (2e+2j+1)T possible divisors among them. Counting the d in the interval proves

    min(A,B) ≤ 4(e+j+2) + (2e+2j+1)T.

This remains true if the range is empty.

### 4. Concentration contradicts a missing column site

Mark the exceptional rows and the runs shorter than 8(t+j+1) as discarded. Initially their number B₀ is at most j−1+8j(t+j+1). The surviving runs are constant by §2. Whenever their ordered list contains more than one column value, take two consecutive surviving runs with different columns, and discard the shorter. The number e of rows between them is at most the number B of already discarded rows. By §3 the update satisfies

    B' + j + 2 ≤ 8(T+1)(B+j+2).

There are at most j such updates. If no run initially survives, all full rows were already counted in B₀. Otherwise at least one survives, and all survivors at the end have the same column. In either case choose a column C (arbitrary if none survived). The number M of holes outside C is at most B+j−1: a discarded full row accounts for one ordinary hole, and all extra holes, including the partial row, cost at most j−1. Hence

    M ≤ [8(T+1)]ʲ [8j(t+j+1)+2j+2].

Some site x in column C is not a hole. If C were fully omitted, it would cost p holes when C is among the first j columns and p−1 otherwise. Every other one of the first j columns contains an entire p-term step-p progression and must also contain a hole. Both cases require at least p+j−1 holes.

For each d=1,…,p−1 the residue line through x modulo d contains at least p sites of [1,N], so there is a p-term progression of step d containing x. Its terms visit each column modulo p exactly once. As x is retained, some hole y outside C belongs to it and d divides |y−x|. A fixed such y serves at most τ(|y−x|)≤T choices of d. Therefore

    p−1 ≤ M T ≤ T [8(T+1)]ʲ [8j(t+j+1)+2j+2].        (1)

### 5. The divisor estimate and quantifiers

The threshold can be made explicit using integers. For m≥1 let Cₘ=(2m)^(m·2ᵐ). For every n≥1,

    τ(n)ᵐ ≤ Cₘ n.

For a prime power qᵃ with q≥2ᵐ, the factor (a+1)ᵐ in τ(n)ᵐ is at most 2^(am)≤qᵃ. For q<2ᵐ, put v=⌊a/(2m)⌋. Then a+1≤2m(v+1)≤2m·2ᵛ, so (a+1)ᵐ≤(2m)ᵐ·2^(vm)≤(2m)ᵐ qᵃ. There are at most 2ᵐ such small primes. Multiplication over the prime factors proves the estimate, also valid at n=1.

For 1≤j≤t and p≥2, (1), t≤2√p and T≥1 give √p≤160j·16ʲ·T^(j+1). Indeed the last bracket in (1) is at most 40jt. With m=8(j+1), raise the inequality to the eighth power and apply Tᵐ≤2Cₘp². Thus

    p² ≤ 2Cₘ (160j·16ʲ)⁸                         (2)

is necessary for an increase by offset j. For a simple uniform threshold, (2) is impossible if p≥2^(2^(64(j+1))). To check the constants, m≥16 and 2m≤2ᵐ give log₂ Cₘ ≤ m²·2ᵐ ≤ 2^(3m). Also 160j·16ʲ ≤ 2^(8+5j) and 1+8(8+5j) ≤ 2^(3m). Thus the base-two logarithm of the right side of (2) is at most 2^(3m+1), strictly below 2^(8m). At the stated threshold we also have j≤t and j<p. Consequently, for L=⌊log₂⌊log₂ p⌋⌋≥128 the waiting time after w is at least ⌊L/64⌋: take j=⌊L/64⌋−1. The constants are large; in particular the sufficient threshold at j=3 is 2^(2^256).

For c₀=p+a colors, the sharpness criterion in the first reference bundle gives w₂(p;c₀)=b+c₀ exactly when b+c₀ is strictly below the first increase of rₚ beyond b. Since b+c₀=w+a+1, the mixed-number claim follows by taking j=a+1. This result concerns progression lengths tending to infinity. The order of rₖ(N) at a fixed k in Erdős #142 remains open.

### Verification of the divisor-count argument in §§1–5

Lean 4.33.1 and leanchecker verify the full divisor-count argument. The final [prime plateau, mixed formula, explicit logarithmic bound and divergence](lean/RigidezDoPlatoPrimo.lean) apply to arbitrary prime inputs. In particular `maran_conjecture_large_prime` proves the conjectured equality for every prime p with ⌊log₂⌊log₂ p⌋⌋ ≥ 256. The [numerical cutoff](lean/LimiarInferiorDosDivisores.lean) uses natural-number inequalities throughout. The [fixed-offset equivalence](lean/MaranEquivaleAoPlato.lean), [divisor cost outside a column](lean/DivisoresForaDaColuna.lean), [uniform divisor-power bound](lean/DivisoresEmPotenciaNatural.lean), [actual long-run lemma](lean/LinhasDeUmaUnicaAusencia.lean), [two-run bound](lean/PassosEntreDuasFaixas.lean) and [retained site in every column](lean/AusenciasPorLinha.lean) all have independently replayable proofs.

The [formal concentration argument](lean/ConcentracaoEmUmaColuna.lean) uses the following equivalent implementation of §4. Split at the first exceptional row and apply induction to the suffix. If its preferred column misses B rows there, temporarily add those B holes. The enlarged transversal still meets every progression. A long singleton prefix and the completed suffix are now two constant bands, separated by one row, with excess budget j−1+B. When their columns differ, §3 bounds the shorter band. Keeping the column of the longer band then loses at most B+1+min(prefix length, suffix length) rows. A short prefix costs at most 8(t+j+1)+1 rows. There are at most j−1 cuts, giving (1) with the displayed constants. This version checks the entire passage from an arbitrary transversal to the lower bound.

The finite audit checks the rotation formula for 95,810 triples, residue cancellation on short admissible arrays and 76,036 progressions through a specified site. The proof of the infinite family is independent of that audit. The proposed all-primes argument is given separately above. The complete Lean formalization of the smaller-prime part and historical priority remain open. [Community proposal in the original project](https://github.com/lefttosolve2/open-math-agents/pull/116939)

With Lean 4.33.1 and a prepared [formal-conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), run the following commands. The first checks hashes, recompiles the manifest in a fresh directory and replays every proof object.

    python3 verify.py /path/to/formal-conjectures
    python3 audit.py
    python3 audit_remainder.py
    python3 frontier_check.py --small-search
    python3 frontier_check.py --band-search
