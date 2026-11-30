# Largest progression-free sets near a prime square

Write rₖ(N) for the largest size of a subset of [1,N] with no positive-step arithmetic progression of k terms. At N=1327²=1,760,929, every length from 1329 through 1339 gives the same maximum, **1,759,603**. The numbers of distinct maximizing subsets are respectively **4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24**. All these sets are identified in the proof. Increasing the forbidden length by one keeps every previous optimizer and adds exactly two. [Center and full eleven-length family](lean/CensoDeOnzeComprimentos.lean)

At the smaller square N=43²=1849, the lengths 45 and 46 both give maximum 1807. There are four maximizing subsets for length 45 and six for length 46. In each set the 42 omitted sites have spacing 43. The possible first omitted sites are 42 through 45 at length 45 and 41 through 46 at length 46. At N=1935 there are still six maximizers of size 1891 for length 46. At N=1936 there is just one, of size 1892, obtained by omitting 1+43i for 1≤i≤44. At N=1937 the maximum stays 1892. [Formal statements at 45 and 46](lean/CensoDosComprimentos45e46.lean)

## A simultaneous formula

Let M≥2, let p be prime, and suppose p+1,…,p+M are composite. Put D=⌊√(p+M)⌋. Suppose 8M+2≤D. Choose nonnegative W and an integer c satisfying

    2(M+1)W ≤ p,     D < c ≤ p,     W+2M+2 ≤ c.

For each t from 0 through W+3, put N=cp−W+t. For each h from 2 through M, put w=W+2h−t. The exact maximum is N−(c−1). There are exactly w maximizing sets. To get each one, take the complement in [1,N] of

    { h+ip−b : 1 ≤ i < c },     0 ≤ b < w.

Thus the width W can grow proportionally to p for fixed M. The proof also chooses arbitrarily large suitable primes for any prescribed M and W, using elementary factorial gaps. At neighboring progression lengths inside the range, exactly two additional sets appear. At neighboring endpoints, the maximum rises by one while the number of maximizers falls by one. Every optimizer on the longer interval contains its endpoint, and removing it gives an optimizer for the shorter interval. Hence exactly one earlier optimizer fails to extend. [General family and arbitrarily large grids](lean/MalhaDeMaximizadoresEmLacunas.lean) · [Restriction to a shorter interval](lean/ExtensoesDeMaximizadores.lean)

At p=1327 the smaller divisors of 1328,…,1339 allow stronger constants. For **every** 48≤c≤1327 and 0≤t≤25 put N=1327c−22+t. For 2≤h≤12 the maximum at length 1327+h is N−(c−1), and precisely 22+2h−t sets attain it. These 1280 disjoint intervals cover 33,280 endpoints. The kernel proof verifies both changes of family described above throughout their applicable ranges. [Classification, counts and changes in both parameters](lean/CensoDeOnzeComprimentos.lean)

## Why only translations occur

Write the omitted sites in order as y₁,…,y꜀₋₁, with sentinels y₀=0 and y꜀=N+1. The shortfall ki−yᵢ can only increase. The preceding disjoint-interval bound pays for any repeated residue among t consecutive holes when that creates a gap short enough to miss an entire k-term progression. If the whole available shortfall is small, each window of t consecutive holes therefore represents all residues modulo t. Sliding that window one site gives yᵢ≡yᵢ₊ₜ modulo t. The same argument with divisors of each integer in (p,p+h] rules out interior spacings larger than p. [Local window and sliding congruence](lean/PeriodoDosLocaisOmitidos.lean) · [Disjoint-interval bound](lean/RigidezPorBlocosDisjuntos.lean)

The displacements uᵢ=ip+h−yᵢ are now nondecreasing. The two endpoints give 0≤uᵢ<cp+2h−N. Take t=cp+2h−N. The sliding congruence forces uᵢ and uᵢ₊ₜ to agree modulo t. Both are in [0,t−1], so they are equal. Monotonicity forces the intermediate displacements to be equal as well. When the windows cover all the indices, this fixes a single common displacement b. Conversely, cutting b sites off the left and t−1−b off the right of the last regular interval realizes every listed translate. A common site excluded from all hole sets shows that no smaller hitting set can work. [Constant displacement](lean/FaseConstanteDosLocaisOmitidos.lean) · [All translates and exact number](lean/ContagemDeTranslacoesOtimas.lean) · [Complements and maximizing subsets](lean/FamiliasDeMaximizadores.lean)

For a sharper local test, let k=p+h, take 2≤d<c≤k−2, and suppose every integer of (p,k] has a divisor in [2,d]. Put w=cp+2h−N, with 1≤w≤p and w+2≤c, and let s=max(w−2h,0). The census holds whenever h(3d+1)+s≤k and h(2d+w+1)+s≤k. At c=k−1 the same census still holds through N=cp. At N=cp+1 a progression of step p first fits. It forces the regular column to have residue one and leaves a unique optimizer when h(3d+1)≤k and h(2d+2h)≤k. [The first progression of step p](lean/OtimosNaPenultimaCor.lean)

## Checks and historical scope

Lean 4.33.1 and its independent kernel checker verified the general theorems and the numerical specializations. The standalone script below compares the predicted families with exhaustive ordered-hole searches at lengths 45 and 46, for c=9,…,12 and N=43c−1,…,43c+3. It also tests every returned set against every admissible progression. These forty enumerations produced 160 optimal sets in 39,143 search nodes. The numerical counts at 1327 come from the general proof.

    python3 verify_optimizer_windows.py

The regular construction, endpoint constraints and local residue obstructions have antecedents in the 2005 work of Landman, Robertson and Culver. Sliding residue windows also appear in this project's earlier prime-row argument. The full classifications throughout intervals, their parameter ranges and the exact counts are the results established here. Historical priority is unconfirmed. Sim, Tan and Wong's 2021 abstract describes results in the overlapping color range. The fixed-k asymptotic of Erdős #142 remains open. [Landman, Robertson and Culver](https://arxiv.org/abs/math/0507019) · [Earlier sliding congruence](lean/JanelasCheiasDeResiduos.lean) · [Sim, Tan and Wong](https://knova.um.edu.my/research_publications_2021_2025/9844/) · [Erdős #142](https://www.erdosproblems.com/142)
