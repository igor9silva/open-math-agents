# The optimizing progression-free sets on the composite diagonal

Let p be an odd prime with p+2 composite and put n=p(p+1)+2. The maximum number of points of [1,n] avoiding a positive-step progression of length p+2 is **p²+1**. There are exactly **2(p+2)** regular subsets attaining it, together with eleven exceptional subsets at p=7 and one at p=13. These are ordinary subsets of the labeled interval, before identifying reflections. [Extremal cardinality, complete family and count in Lean](lean/ConjecturaEExtremosDaDiagonal.lean) · [Definition of the extremal function](https://www.erdosproblems.com/142)

Each regular optimizer omits the p sites

    c+p, c+2p, …, c+p²

for one choice c∈{1,2}. It omits one further site (3−c)+jp, with 0≤j≤p+1, and keeps every other point. Together with the twelve exceptional sets this classifies the witnesses at the length immediately below the transition in Conjecture 4.1 of Maran, Reddy, Sharma and Tripathi. Their lower-bound coloring is the choice c=2, j=0. The statement counts the underlying sets of omissions. Assigning labels to singleton colors introduces a separate combinatorial factor. [2018 paper, Theorem 2.1 and Conjecture 4.1](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [All patterns hit every progression](lean/ConstrucaoDasDuasColunas.lean)

## Why there are only two possible columns

Write H for a hitting set of at most p+1 omissions. The same singleton-row argument that proves the upper bound one site later produces a line of holes of step p. Extend it as far as possible. If a is the first hole and B the length, the divisor-cover obstruction still gives a≤2p and a+Bp>n−p. Both estimates apply even though the last row now has four sites. In particular B≥p−1. For p=43 a central pair in a 14-row block supplies the initial line. [Line and boundary bounds](lean/CadeiaDaColoracaoExtremal.lean) · [The 14-row case](lean/SementeExtremalDeQuarentaTres.lean)

Suppose the line has residue different from 1 and 2. The two disjoint progressions of step p starting at 1 and 2 each need an extra hole. Thus B=p−1, and the line starts at p+c with 3≤c≤p. Its holes are c+ip for 1≤i≤p−1. The step-one progressions in the first and last p+2 sites force one additional hole x≤p+2 and the other strictly above p². Maximality says c and c+p² are both absent from H.

Reflect if necessary so that 2c≥p+3. Reflection replaces c by p+3−c. Put D=⌊(p+1)/4⌋. For each d∈{D−1,D}, the progression beginning at c−2d and ending at c+(p−1)d is legal. All its points are below the far extra hole. It misses the prescribed diagonal because p is prime, and its only term congruent to c modulo p is the missing point c. Hence it must contain x. The positive distance |x−c| is divisible by both D−1 and D. Their product exceeds p, whereas |x−c|≤p. This excludes every interior column. The two-divisor argument itself works for primes p≥19. [Interior-column obstruction](lean/ResiduoInteriorDaColoracao.lean) · [Reflection and classification](lean/FormaDasColoracoesExtremais.lean)

If the line has residue c=1 or 2, it starts no later than p+c. The far-end inequality now gives B≥p. The other boundary column needs another hole, so B=p, a=p+c and exactly one extra hole lies in that other column. Conversely, every listed pattern hits every progression. For a step below p the p middle terms visit every residue. If the middle occurrence in column c lands on its first or last missing endpoint, a second occurrence lies on the line. A progression of step p starts at 1 or 2, so it meets either the line or the extra hole. Taking complements yields the claimed progression-free sets.

## Finite certificates and the exceptional sets

The kernel checks each small classification by allocating the two surplus holes among the rows. Long runs of singleton rows either force one of the regular patterns or are impossible. Every remaining placement is checked by partitioning the possible row choices according to the first segment that meets a specified progression. A cut with step zero partitions by the complement of an already listed set. A hitting set distinct from every listed set would have to survive all the cuts. Lean verifies the coverage of the placements as well as the soundness of every cut. [Row choices and placement theorem](lean/ClassificacaoFinitaDaDiagonal.lean) · [Soundness of the exclusions](lean/ArvoreComExclusaoDeOtimos.lean)

| p | Optima | Additional patterns | Placements checked by certificates | Total cuts |
|---:|---:|---:|---:|---:|
| 7 | 29 | 11 | 28 | 2,351 |
| 13 | 31 | 1 | 86 | 3,530 |
| 19 | 42 | 0 | 120 | 2,961 |
| 23 | 50 | 0 | 159 | 3,817 |
| 31 | 66 | 0 | 45 | 744 |
| 37 | 78 | 0 | 6 | 32 |

The exceptional set of omissions at p=13 is {14,21,34,47,60,73,86,99,112,125,138,151,164,171}. The Lean file contains all eleven at 7. Both C++ enumerators returned precisely the same entire families at these six primes and at p=43 (90 sets). A third program checks every witness against every progression. The optional generator reconstructs every certificate action and compares it against the integers embedded in the proof. At p=37, the longest certificate requires seven cuts. [Explicit exceptional sets](lean/PadroesDosOtimosPequenos.lean) · [Direct witness verification and terminal progressions](lean/VerificaOsPadroesExcepcionais.lean) · [Reconstruct the separation trees](regenerate_classification.py)

## The adjacent intervals

Set m=p(p+1). All the listed omission sets have p+1 sites and avoid site 3. A smaller hitting set would admit an enlargement to p+1 holes containing 3, contradicting the classification. Each listed set misses a specific progression ending at m+3. Thus no set of at most p+1 holes hits all progressions at m+3, which proves Conjecture 4.1. In the regular case the missed progression starts at 3 and has step p. [Kernel proof from the complete list](lean/ConsequenciasDaListaDeOtimos.lean)

Only one listed set contains the final site m+2. Its progression-free complement is the unique optimum on [1,m+1]. In the shorter interval it omits precisely 1+p,1+2p,…,1+p² and includes m+1. By uniqueness, deleting this last site forces the maximum to drop by one. This gives rₚ₊₂(m)=p², and rₚ₊₂(m+j)=p²+1 for j=1,2,3. The neighboring mixed number w₂(p+2;p+1)=m+2 follows from the first interval with at least p+1 necessary omissions. [Uniqueness and the four values](lean/IntervaloComUmUnicoOtimo.lean)

    python3 verify.py /path/to/formal-conjectures
    python3 verify_classification.py --both
    python3 regenerate_classification.py
