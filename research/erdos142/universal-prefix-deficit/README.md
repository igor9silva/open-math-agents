# Every progression length has incompatible optimal prefixes by its square

Write rₖ(n) for the largest cardinality of a subset of {1,…,n} containing no k-term arithmetic progression with positive difference. For **every k ≥ 3** and **every** k-progression-free set A of natural numbers, there is an n ≤ k² with

    |A ∩ {1,…,n}| < rₖ(n).

The statement holds for finite and infinite A. Equivalently, even inside [1,k²] it is impossible to optimize every prefix with one set. The least factor Cₖ by which a single infinite free set can approximate every prefix optimum satisfies **Cₖ ≥ 1+1/k²**. This resolves the exceptional-length question in our earlier density estimate. The main fixed-k asymptotic formula asked for in Erdős #142 remains open. [Final Lean theorems](lean/NenhumComprimentoAtingeTudo.lean) · [Earlier density theorem](https://github.com/igor9silva/open-math-agents/tree/2ee871335cf8fd8da0b49bb1d316caeb7ab425a9/research/erdos142/simultaneous-loss-density) · [Project statement and status](https://lefttosolve.com/p/Erdos142.erdos_142)

## First incompatible horizon

Let F(k) be the least H for which every k-progression-free set misses a prefix maximum somewhere by H. Write m for the odd member of {k−1,k}, and q for the least prime divisor of m. The first horizon satisfies

    q(k−1) < F(k) ≤ qk     (k ≥ 3, k ≠ 4),
    F(4) = 13,             F(k)/(kq) → 1 as k → ∞.

For example, 120 < F(25) ≤ 125. The limit ranges over all lengths. At prime lengths the scale is quadratic. At lengths with odd member divisible by 3 it is linear. [Definition, bounds and four-term value](lean/PrimeiroHorizonteIncompativel.lean) · [Formal limit](lean/AssintoticaDoPrimeiroHorizonte.lean)

The lower bound constructs a single maximizer for every n ≤ q(k−1). For odd k=m, keep the nonmultiples of m. Each possible step is less than q and coprime to m, so any m-term progression would meet a multiple. Disjoint consecutive m-blocks give the matching count rₖ(n)=n−⌊n/m⌋. For even k=m+1, remove 1+jm for 1 ≤ j < q. Here rₖ(n)=n−⌊(n−1)/m⌋ for 1 ≤ n ≤ qm. To bound the number of holes, we formalize the induction of Landman, Robertson and Culver, §3, II(i), in translated intervals. For any j < q, every interval of length jm+1 needs at least j holes. The construction and its upper bounds give a consistent family of optima. The upper bound on F(k) then follows from the incompatible constructions below. For k=4 a witness attains every optimum through 12, but the maxima at 5 and 13 are incompatible. [Interval induction](lean/LacunasNoLimiarDeLandman.lean) · [Simultaneous constructions](lean/PrefixosExatosAteOPrimeiroDivisor.lean) · [Landman, Robertson and Culver, §3](https://arxiv.org/abs/math/0507019)

## Prime lengths and their successors

If k = p ≥ 3 is prime, an exact prefix optimizer must follow the classical greedy p-Stanley sequence, shifted to start at 1. Its p²-prefix has (p−1)² elements. Delete the multiples p,2p,…,(p−1)p and the points at distances 2,…,p−1,p+1 from p². The remaining set has at least (p−1)²+1 points and is still free. A step other than p must meet one of the deleted multiples unless the progression ends at p², where the boundary deletions suffice. For step p each residue contains a deletion. For every n ≤ p(p−1), the nonmultiples of p attain the exact value rₚ(n)=n−⌊n/p⌋ simultaneously. Hence the first incompatible horizon is greater than p(p−1) and at most p². In particular the quadratic order of the universal bound is necessary along primes. The prime factor bound improves to 1+1/(p−1)². [Prime construction](lean/UmaTrocaNoQuadradoPrimo.lean) · [Prime bracket and factor](lean/PrimeiroDefeitoNosPrimos.lean)

If k = p+1 for prime p ≥ 5, set H = p²+p−1. Simultaneously optimizing through p² forces omission of 1+jp for 1 ≤ j < p. At H each residue 2,…,p−1 modulo p has a complete progression of length p+1 and requires another omission. This would require at least 2p−3 omissions. A competitor needs only 2p−4. Write w = 1+(p−1)p and omit 1+jp for 1 ≤ j ≤ p−2, together with w−(p−1) and w+2,…,w+(p−2). For example, at k = 6 this leaves 23 elements of [1,29]; an exact prefix witness would have at most 22 there. The proof checks all steps d ≤ p. The remaining length k = 4 already incurs a deficit by 13. [Successor construction](lean/TrocaNoSucessorPrimo.lean) · [Counting obstruction](lean/DefeitoNoSucessorPrimo.lean) · [Four-term obstruction](lean/ObstrucaoDosQuatroTermos.lean)

## Composite odd side

Let m be the odd member of {k−1,k}, assume m is composite and let q be its least prime divisor. We prove a deficit by **qk**, with q² ≤ m.

1. An exact witness must follow any free initial trace in which every omitted point completes a progression with earlier points. If it skips an allowed point, that trace already gives a larger count at the first disagreement. For k=m, the forced omissions include jm for 1 ≤ j < q. For k=m+1 they include 1+jm on the same range. The unit property gcd(d,m)=1 for d < q establishes the freeness of these traces and the progressions completed by their omissions. [Rigidity](lean/RigidezDeUmPrefixoGuloso.lean) · [Odd grid](lean/GradeInicialImpar.lean) · [Even grid](lean/GradeInicialPar.lean)

2. All q−1 forced omissions lie in one residue class modulo q. Each of the other q−1 residues in [1,qk] contains a disjoint k-term progression of step q. An exact witness therefore needs at least 2q−2 omissions. [Counting lemma](lean/ContagemComClasseRepetida.lean) · [Grid application](lean/ColisaoNasGradesIniciais.lean)

3. A prime period s with q < s ≤ k and qk < (2q−2)s gives a competitor with at most 2q−3 omissions: delete all multiples of s from [1,qk]. Each possible step is at most q, and the first s terms of the progression hit a multiple. For a short conventional existence proof, Nagura supplies a prime between 5k/6 and k when 5k/6 > 25. The smaller composite cases are finite. The Lean proof supplies its own estimates and finite certificates for all k. [Periodic competitor](lean/PeriodoPrimoConcorrente.lean) · [Composite theorem](lean/ObstrucaoNosComprimentosCompostos.lean) · [Nagura, 1952](https://doi.org/10.3792/pja/1195570997)

The number-theoretic part of the formal proof uses 51 covering primes for 11 ≤ k < 16·4¹⁰. Above that range a small q uses the factorial-period construction. For q ≥ 11, an elementary refinement of the central-binomial-coefficient proof of Bertrand's postulate gives a prime in (9t,16t] for t ≥ 4¹⁰; use t = ⌊k/16⌋. Here a factor bounded by binom(9t,t) accounts for primes up to 9t, and binom(9t,t) ≤ 32ᵗ leaves room in the standard estimate. The cases 9 and 10 use the earlier three-class argument. [Finite prime cover](lean/PrimosAteDezesseisMilhoes.lean) · [Binomial estimate](lean/CoeficientesEmIntervaloPrimo.lean) · [Prime interval](lean/PrimoEntreNoveEDezesseis.lean)

## Context and reproduction

The prime digit sequence is due to Szekeres. Gerver and Ramsey studied the ascending greedy sequence at composite lengths and the reciprocal-sum problem. Landman, Robertson and Culver, and subsequently Maran and coauthors, studied the mixed van der Waerden numbers governing holes in individual intervals. Ahmed, Dybizbański and Snevily studied unique extremizers and a finite symmetric greedy construction. The contribution here appears to be the common finite cutoff for failure of any single optimizer, its explicit estimates and a kernel-checked proof. Historical priority for those simultaneous statements is unestablished. [Gerver and Ramsey](https://doi.org/10.1090/S0025-5718-1979-0537982-0) · [Landman, Robertson and Culver, §3](https://arxiv.org/abs/math/0507019) · [Maran et al.](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Ahmed, Dybizbański and Snevily](https://doi.org/10.37236/3007)

This is a follow-up to the 28–29 November 2026 Left to Solve marathon, developed with OpenAI Codex. The pinned sources include Connor Anderson's interval results and witeg4's progression-product lemmas. The manifest records every imported module and hash. With Lean 4.33.1 and a prepared formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 run the verifier to rebuild from source and independently replay the proof objects. [Source manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
