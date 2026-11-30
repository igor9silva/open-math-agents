# The optimizing progression-free sets on the composite diagonal

Let p≥41 be a prime with p+2 composite and put n=p(p+1)+2. The maximum number of points of [1,n] avoiding a positive-step progression of length p+2 is **p²+1**. There are exactly **2(p+2)** subsets attaining it. These are ordinary subsets of the labeled interval, before identifying reflections. [Extremal cardinality, complete family and count in Lean](lean/ContagemDasDuasColunas.lean) · [Definition of the extremal function](https://www.erdosproblems.com/142)

Each optimizer omits the p sites

    c+p, c+2p, …, c+p²

for one choice c∈{1,2}. It omits one further site (3−c)+jp, with 0≤j≤p+1, and keeps every other point. This classifies the witnesses at the length immediately below the transition in Conjecture 4.1 of Maran, Reddy, Sharma and Tripathi. Their lower-bound coloring is the choice c=2, j=0. The statement counts the underlying sets of omissions. Assigning labels to singleton colors introduces a separate combinatorial factor. [2018 paper, Theorem 2.1 and Conjecture 4.1](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [All patterns hit every progression](lean/ConstrucaoDasDuasColunas.lean)

## Why there are only two possible columns

Write H for a hitting set of at most p+1 omissions. The same singleton-row argument that proves the upper bound one site later produces a line of holes of step p. Extend it as far as possible. If a is the first hole and B the length, the divisor-cover obstruction still gives a≤2p and a+Bp>n−p. Both estimates apply even though the last row now has four sites. In particular B≥p−1. For p=43 a central pair in a 14-row block supplies the initial line. [Line and boundary bounds](lean/CadeiaDaColoracaoExtremal.lean) · [The 14-row case](lean/SementeExtremalDeQuarentaTres.lean)

Suppose the line has residue different from 1 and 2. The two disjoint progressions of step p starting at 1 and 2 each need an extra hole. Thus B=p−1, and the line starts at p+c with 3≤c≤p. Its holes are c+ip for 1≤i≤p−1. The step-one progressions in the first and last p+2 sites force one additional hole x≤p+2 and the other strictly above p². Maximality says c and c+p² are both absent from H.

Reflect if necessary so that 2c≥p+3. Reflection replaces c by p+3−c. Put D=⌊(p+1)/4⌋. For each d∈{D−1,D}, the progression beginning at c−2d and ending at c+(p−1)d is legal. All its points are below the far extra hole. It misses the prescribed diagonal because p is prime, and its only term congruent to c modulo p is the missing point c. Hence it must contain x. The positive distance |x−c| is divisible by both D−1 and D. Their product exceeds p, whereas |x−c|≤p. This excludes every interior column. The two-divisor argument itself works for primes p≥19. [Interior-column obstruction](lean/ResiduoInteriorDaColoracao.lean) · [Reflection and classification](lean/FormaDasColoracoesExtremais.lean)

If the line has residue c=1 or 2, it starts no later than p+c. The far-end inequality now gives B≥p. The other boundary column needs another hole, so B=p, a=p+c and exactly one extra hole lies in that other column. Conversely, every listed pattern hits every progression. For a step below p the p middle terms visit every residue. If the middle occurrence in column c lands on its first or last missing endpoint, a second occurrence lies on the line. A progression of step p starts at 1 or 2, so it meets either the line or the extra hole. Taking complements yields the claimed progression-free sets.

## Smaller primes and independent reproduction

At p=7 the row enumeration gives 29 optimizers, including 11 additional shapes. At p=13 it gives 31, with one extra set of omissions:

    14, 21, 34, 47, 60, 73, 86, 99, 112, 125, 138, 151, 164, 171.

For p=19,23,31,37 the enumeration gives exactly the displayed two-column family, with 42, 50, 66 and 78 sets. The ordered-hole search independently generated exactly the same sets at these six primes, including both exceptions lists. The verifier tests every returned witness against every progression and can reproduce both enumerations. The generic Lean classification above applies from 41. Historical priority for the classification is unestablished. The 2021 paper of Sim, Tan and Wong treats the range with at most k colors at length k. Its abstract alone does not determine whether its results imply this classification. [Finite enumerators and checks](verify_classification.py) · [Sim, Tan and Wong, publisher DOI](https://doi.org/10.4134/BKMS.b200718)

    python3 verify.py /path/to/formal-conjectures
    python3 verify_classification.py --both --primes 7 13 19 23 31 37
