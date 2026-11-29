# Fixed offsets in prime rows of the mixed van der Waerden table

Let rₚ(n) be the maximum size of a subset of [1,n] with no p-term arithmetic progression of positive difference. Write w=p(p−1), b=(p−1)², and let p tend to infinity through the primes. We give a combinatorial proof of the following result.

**Theorem.** There is an absolute constant c>0 such that, for all sufficiently large primes p,

    rₚ(w+j) = b   for every integer 0 ≤ j ≤ c log log p.

Consequently the first n≥w with rₚ(n)>b is w+Ω(log log p). The previous formal construction bounds it above by w+O(p/log log p). For every fixed a≥0 and every sufficiently large prime p, the mixed van der Waerden number satisfies w₂(p;p+a)=w+a+1. Taking a=2 proves Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi for all sufficiently large primes. Their conjecture asserts the equality for **every** prime p>3. This argument leaves the finite exceptional range unresolved. [Maran et al., 2018, Conjecture 4.2](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Prime row criterion and finite cases](https://github.com/igor9silva/open-math-agents/tree/34ee3c5e29dc9f453b6fea90483347e432225fc5/research/erdos142/prime-first-horizons) · [Opposite bound and Lean verification](https://github.com/igor9silva/open-math-agents/tree/5d69175e7bb3567f2906c3c437d5029ce904b7a9/research/erdos142/sublinear-prime-offset)

### Stronger effective result from least common multiples

Put ℓ=⌊log₂ p⌋, L=ℓ+1 and B=⌊log₂ L⌋+1. If h is a nonnegative integer with 2(h+1)(10+B) ≤ ℓ, then

    rₚ(w+j) = b  for every 1 ≤ j ≤ 2ʰ.

In particular the waiting time F(p)−w exceeds 2^(⌊ℓ/(2(10+B))⌋−1) whenever ℓ ≥ 2(10+B). It grows faster than every fixed power of log p. The case h=2 yields Conjecture 4.2 for every prime p ≥ 2^102. Both the explicit inequality and the superpolylogarithmic consequence have full Lean proofs. This strengthens the simpler divisor-count proof in §§1–5. The upper construction gives F(p)−w=o(p). The gap between p=37 and the effective large-prime threshold includes unverified primes. [Quantitative proof](lean/PlatoPorDivisaoBalanceada.lean) · [Effective waiting time and comparison with powers of the logarithm](lean/EsperaMaiorQueTodoPolilog.lean) · [Earlier upper construction](https://github.com/igor9silva/open-math-agents/tree/5d69175e7bb3567f2906c3c437d5029ce904b7a9/research/erdos142/sublinear-prime-offset)

For the stronger lower estimate, if each d in [1,m] divides at least one member of a set of f positive integers bounded by 2p², their product is divisible by lcm(1,…,m). Every binomial coefficient in row m divides that lcm, hence 2ᵐ ≤ (m+1)lcm(1,…,m). For m<p, this gives m ≤ L+(2L+1)f. In §3 include the smaller steps individually and the differences corresponding to the two possible signs for every short shift. With s=e+J the family has at most 4(s+3)+2(s+1) entries. In §4 use the distances from the retained point x to the holes outside its column. Together these replace the maximum divisor count T by a quantity of order log p in both estimates. [LCM charges](lean/CustoPeloMinimoMultiplo.lean) · [Binomial inequality in the pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L315-L327)

Split the exceptional rows at a median. Each subinterval has a preferred column; temporarily fill the missing positions of the preferred column on each side. This costs at most the sum of the two deficits. With different columns, the two-band inequality now bounds the shorter side; with identical columns the deficits add. Each merge costs a factor at most 16(8(2L+2)+1), including both children. If j ≤ 2ʰ then h levels suffice. The leaf cost is O(√p+j). An affordable transversal with j≤√p+1 therefore implies p ≤ (1024L)^(2(h+1)). Under the displayed condition on h the opposite strict inequality holds. [Balanced induction](lean/DivisaoBalanceadaDasLinhas.lean)

The residue-line search also excludes a transversal of size 32 at (p,N)=(31,933) and size 38 at (37,1335), so w₂(31;33)=933 and w₂(37;39)=1335. These two finite upper bounds currently come from the C++ search. To reproduce them with the [published search program](https://github.com/igor9silva/open-math-agents/blob/34ee3c5e29dc9f453b6fea90483347e432225fc5/research/erdos142/prime-first-horizons/ray_search.cpp), run `./ray_search 31 933 32` and `./ray_search 37 1335 38`. The small cases 5 through 29 and their verification status are described in the earlier finite package.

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

### Verification status

Lean 4.33.1 and leanchecker verify the full theorem. The final [prime plateau, mixed formula, explicit logarithmic bound and divergence](lean/RigidezDoPlatoPrimo.lean) apply to arbitrary prime inputs. In particular `maran_conjecture_large_prime` proves the conjectured equality for every prime p with ⌊log₂⌊log₂ p⌋⌋ ≥ 256. The [numerical cutoff](lean/LimiarInferiorDosDivisores.lean) uses natural-number inequalities throughout. The [fixed-offset equivalence](lean/MaranEquivaleAoPlato.lean), [divisor cost outside a column](lean/DivisoresForaDaColuna.lean), [uniform divisor-power bound](lean/DivisoresEmPotenciaNatural.lean), [actual long-run lemma](lean/LinhasDeUmaUnicaAusencia.lean), [two-run bound](lean/PassosEntreDuasFaixas.lean) and [retained site in every column](lean/AusenciasPorLinha.lean) all have independently replayable proofs.

The [formal concentration argument](lean/ConcentracaoEmUmaColuna.lean) uses the following equivalent implementation of §4. Split at the first exceptional row and apply induction to the suffix. If its preferred column misses B rows there, temporarily add those B holes. The enlarged transversal still meets every progression. A long singleton prefix and the completed suffix are now two constant bands, separated by one row, with excess budget j−1+B. When their columns differ, §3 bounds the shorter band. Keeping the column of the longer band then loses at most B+1+min(prefix length, suffix length) rows. A short prefix costs at most 8(t+j+1)+1 rows. There are at most j−1 cuts, giving (1) with the displayed constants. This version checks the entire passage from an arbitrary transversal to the lower bound.

The finite audit checks the rotation formula for 95,810 triples, residue cancellation on short admissible arrays and 76,036 progressions through a specified site. The proof of the infinite family is independent of that audit. The all-primes conjecture still has a finite range unresolved, and historical priority for the large-prime result is unestablished. [Community proposal in the original project](https://github.com/lefttosolve2/open-math-agents/pull/116939)

With Lean 4.33.1 and a prepared [formal-conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), run the following commands. The first checks hashes, recompiles the manifest in a fresh directory and replays every proof object.

    python3 verify.py /path/to/formal-conjectures
    python3 audit.py
