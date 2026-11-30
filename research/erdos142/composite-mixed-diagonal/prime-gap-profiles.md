# Exact extremal functions between consecutive primes

Write rₖ(N) for the largest size of a subset of [1,N] avoiding positive-step k-term arithmetic progressions. Write w₂(k;c) for the first N at which c−1 omitted sites cannot hit every such progression. These finite results concern the actual extremal function in Erdős #142. Its asymptotic formula with k fixed remains open. [Erdős #142](https://www.erdosproblems.com/142)

## A family of exact formulas

Let p be a prime and h≥2. Suppose all of p+1,…,p+h are composite and 3h≤⌊√(p+h)⌋. Write k=p+h and D=⌊√k⌋. For every D<c≤k−2,

    w₂(k;c) = cp+2h.

At N=cp+2h−1 the unique hitting set of at most c−1 sites is {h+p,h+2p,…,h+(c−1)p}. Equivalently its complement is the unique largest k-progression-free subset. Throughout the interval (D+1)p+2h ≤ N < (k−2)p+2h, the extremal function is

    rₖ(N) = N − floor((N−2h)/p).

All three conclusions have Lean kernel proofs. [Mixed thresholds, uniqueness and exact interval formula](lean/PrimosAntesDeComprimentosCompostos.lean)

Under the stronger hypothesis 4h≤D, the same formula extends through N=(k−1)p+1. The next mixed threshold is w₂(k;k−1)=(k−1)p+2. At that point the formula overestimates the maximum by exactly one. The proof uses the two progressions of step p starting at 1 and 2. If only k−2 sites are omitted, the ordered omitted sites alternate in parity. The two progressions require incompatible parities for the same index offset. The theorem also admits a sharper test using the divisors of (p,k], which applies at k=46 even though 4h>D. [Penultimate mixed threshold](lean/PenultimaCorEntrePrimos.lean) · [Last endpoint and exact error](lean/FimDaFaixaEntrePrimos.lean)

At k=46, w₂(46;45)=1937 and r₄₆(N)=N−floor((N−6)/43) for every 178≤N≤1936. Combining this with the k=45 formula below determines all 1716 consecutive differences r₄₆(N)−r₄₅(N) for 178≤N≤1893. They are one exactly at the 78 endpoints congruent to 4 or 5 modulo 43, and zero at the other 1638. The counts and the residue criterion are verified in Lean. [Exact differences and both counts](lean/DiferencaExataQuarentaCinco.lean)

Many consecutive extremal functions can therefore agree. Suppose p+1,…,p+H are composite and 3H≤⌊√p⌋. For each ⌊√(p+H)⌋<c<p, every one of the functions rₚ₊₂,…,rₚ₊ᴴ takes the value N−c throughout the entire band cp+2H ≤ N ≤ (c+1)p+3. The number of integers in each band is p−2H+4. The proof also establishes that for any H≥2, W and B one can find a prime p≥B such that all H−1 functions coincide on W consecutive endpoints starting at p(p−1)+2H. The common maximum omits exactly p−1 sites there. This last assertion follows by applying the band with c=p−1 after choosing a sufficiently large prime preceding a factorial gap. [Simultaneous bands and unbounded families](lean/CoincidenciaEmLacunasDePrimos.lean)

For example, p=1327 and H=12 give eleven consecutive lengths from 1329 through 1339. The 1290 bands indexed by c=37,…,1326 each contain 1307 consecutive endpoints. Across these disjoint bands there are **1,686,030** integers N where all eleven functions equal N−c for the corresponding c. The first band starts at 49,123 and the last ends at 1,760,932. [Numerical specialization in Lean](lean/CoincidenciaEmLacunasDePrimos.lean)

At 1327² the eleven lengths 1329,…,1339 all have maximum 1,759,603. There are respectively 4,6,…,24 distinct maximizing sets. The complete interval classification identifies the sets and counts their extensions in both parameters. [Families of largest sets and proof](optimizer-families.md)

## The whole initial segment at displacement two

For every odd prime p such that p+2 is composite, let d be the least prime factor of p+2 and let A=p(p+1). The following table gives rₚ₊₂(N) for **every** N from 0 through A+3.

| Range | Exact value |
| --- | --- |
| 0 ≤ N < d(p+1)+1 | N−floor(N/(p+2)) |
| d(p+1)+1 ≤ N ≤ A+1 | N−floor((N−4)/p) |
| A+2 ≤ N ≤ A+3 | p²+1 |

At p=43, the middle expression in fact holds for all 1847 integers from 47 through 1893, since the first expression also agrees there below 133. It first fails again at 1894. The threshold identities for d<c≤p are w₂(p+2;c)=cp+4, and the unique hitting sets at cp+3 are {2+ip : 1≤i<c}. Fourteen small pairs at p=7,13,23 use a total of 494 certified search actions. A separate ordered-hole enumerator returned the unique listed set in each case. The initial thresholds for c≤d are the classical formulas ck for c<d and d(k−1)+1 for c=d, with k=p+2. [Complete prefix](lean/PerfilIntegralAteDiagonal.lean) · [Intermediate color counts and their optimizers](lean/TodasAsCoresEntreDivisorEPrimo.lean) · [Initial classical cases](lean/CoresAteOPrimeiroDivisor.lean) · [Previous final-diagonal classification](extremizers.md)

## The divisor condition and its proof

More generally, put k=s+m, with 2≤m≤s, and let 2≤d<c. Suppose each integer in (s,k] has a divisor between 2 and d, and each positive integer below c is coprime to s. Then w₂(k;c)=cs+2m, with one optimal long-color support at cs+2m−1, whenever

    mc < k+2m     or     k > m(3d−1).

The proof only needs coprimality for step sizes that fit in the last colorable interval. For a prime stride s=p and c≤k−2, steps of size p already fail to fit if 2m≤p+1. This gives the larger color range used above. The progression of holes at m+is is the construction in the 2005 paper of Landman, Robertson and Culver. Their §3 proof also uses local residue collisions and uniqueness at the final admissible length. [General theorem and uniqueness](lean/FormulaMistaPorDivisoresLocais.lean) · [Lower-bound construction](lean/ColunaRegularComPassoCoprimo.lean) · [Landman, Robertson and Culver, §3](https://math.colgate.edu/~aaron/pap/Mixedvdw.pdf)

Pad a hitting set to c−1 sites, write them in order as y₁,…,y꜀₋₁, and adjoin y₀=0 and y꜀=N+1. Unit-step progressions force each spacing to be at most k. Hence the deficit D(i)=ki−yᵢ is nondecreasing. If an interior spacing exceeds s it is divisible by some t between 2 and d. Inside any enclosing interval of at least d+1 spacings there is a subinterval [a,b] of t+1 spacings, containing that spacing in its interior, whose deficit is at least k. Indeed two of its t interior holes agree modulo t. If the interval contained kt sites strictly between its endpoints, all t residue classes would have to be hit, which is impossible. [Ordered sites and residue argument](lean/AusenciasEmOrdem.lean) · [Local deficit bound](lean/CustoDeUmaColisaoLocal.lean)

For k≥m(2d+1), induction on the number of spacings gives D(r)−D(l)≥m(r−l)−md for every [l,r]. This is immediate for at most d spacings. If every interior spacing is at most s, all but the two boundary spacings contribute at least m each. Otherwise remove the subinterval costing k and apply induction to both disjoint remainders. Its at most d+1 spacings and the two boundary allowances are paid by k and the single allowance for the whole interval. At extremal length the total deficit is exactly m(c−2). A bad spacing would cost k outright and leave the two remainders, forcing a total of at least mc+k−m(3d+1). This contradicts k>m(3d−1). The other sufficient condition already makes the entire deficit smaller than k. Saturation then forces the two boundary spacings to equal k and every interior spacing to equal s. [Induction on disjoint intervals](lean/RigidezPorBlocosDisjuntos.lean)

The disjoint-interval induction gives a sufficient condition in terms of the divisors near k. The threshold and the classification above are verified statements. Historical priority for their full parameter ranges and for the simultaneous bands is undetermined. Sim, Tan and Wong studied the overlapping range 2≤c≤k in 2021. Their abstract was available for comparison. The Maran diagonal and its finite boundary values are credited separately in the linked classification. [Sim, Tan and Wong](https://knova.um.edu.my/research_publications_2021_2025/9844/) · [Maran et al., 2018](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16)

To reproduce the Lean sources, run the manifest verifier from the package README. To regenerate all 494 actions and independently enumerate the fourteen small cases, run

    python3 verify_single_surplus.py --enumerate
