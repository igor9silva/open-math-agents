# A short integer certificate excluding 44 points modulo 101

Every subset of ℤ/101ℤ avoiding four-term progressions of nonzero step has at most **43** elements. This certificate gives an independent finite upper bound with a short integer check. Two larger exhaustive searches previously obtained the sharper value 31, and a previous end-to-end Lean proof gave the bound 44. The new calculation uses 437 affine shapes, a 101-entry integer vector and a 50-by-50 integer matrix. [Earlier end-to-end Lean bound](https://github.com/igor9silva/open-math-agents/tree/55b8c48ec30f351f5ab5578ab171bcaad2dc62ca/research/erdos142/cyclic101-certified-44) · [Exhaustive searches for 31](https://github.com/igor9silva/open-math-agents/tree/df5f4c11a00459779dc2e36e48d087523d12578d/research/erdos142/independent-31-enumerations) · [Finite question on TheoremDB](https://theoremdb.org/statements/P2622/)

## Reproduce the finite proof

    python3 check_exact.py

Python 3's standard library suffices. The checker reconstructs every affine orbit and every coefficient using integers. Its positive residual sum is **1,420,647,686,825**. A 44-set would force the same linear form to be at least **3,294,000,000,000**, giving a strict gap of **1,873,352,313,175** in normalized units. The included Lean source proves the sum-of-squares inequality and the reduction by affine symmetry with only the standard axioms. The finite coefficient calculation in this version is checked by Python. To replay the Lean modules, use Lean 4.33.1 and a built checkout of the project's [pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).

    python3 verify.py /path/to/formal-conjectures

## Proof of the certificate

Suppose A is a progression-free set of size 44. For each finite subset S of the field, let y(S) be the fraction of the 10,100 invertible affine maps taking S inside A. These numbers lie in [0,1] and agree on affine-equivalent sets. In particular y(∅)=1 and y({0,1,2,3})=0. For each S,

    ∑_{z outside S} y(S ∪ {z}) = (44−|S|) y(S).

Indeed, after placing S inside A there are exactly 44−|S| choices of the image of the additional point. We use the identities for one representative of each shape of sizes 0, 1, 2 and 3. [Affine invariance](lean/IncidenciasAfins.lean) · [One-point extensions](lean/ExtensaoDePadroes.lean)

Write P(r,i)={i−r,i+r}. From the integer vector u and matrix L in the JSON file form C(d)=∑ᵢ uᵢuᵢ₊𝒹, with subscripts taken modulo 101, and G=LLᵀ, with rows indexed by the radii 1,…,50. Then

    ∑_{r,s=1}^{50} ∑_{d mod 101} G[r,s] C(d) y(P(r,0) ∪ P(s,d)) ≥ 0.

For each affine map g, write X(S)=1 when g(S) lies in A and 0 otherwise. For each column j of L square the sum ∑ᵣ,ᵢ L[r,j]uᵢX(P(r,i)). Average over g and sum over j. The product of two indicators is the indicator of the union. Translation invariance reduces the two centers i and t to 0 and t−i. Grouping equal differences yields the displayed expression. [Kernel-checked sum of squares](lean/QuadradosDeIncidenciasAfins.lean) · [Reduction to a two-parameter coefficient table](lean/NormalizaQuadradosDasIncidencias.lean)

The checker records the coefficients of this nonnegative expression by affine shape. It subtracts the supplied integer multiples of the normalization, progression and one-point extension identities. The first multiplier is −3,294,000,000,000. Every other identity has right-hand side zero. Hence the remaining linear form must be at least 3,294,000,000,000. Since each y(S) belongs to [0,1], the sum of its positive coefficients bounds the same form above. The two integers printed by the checker contradict one another. A larger progression-free set would contain a 44-element subset, so 43 is an upper bound as well.

The coefficients were found using semidefinite optimization and then rounded to an integer Gram factor. Reproduction needs only the displayed square identity and the certified integers. Using group symmetry and semidefinite programming to count arithmetic progressions has precedents, including Sjöland's work on three-term progressions. Historical priority for this particular certificate is unconfirmed. The fixed-length asymptotic requested in Erdős #142 remains open. [Sjöland, 2014](https://research.aalto.fi/en/publications/real-algebraic-geometry-in-additive-number-theory/) · [Erdős #142](https://www.erdosproblems.com/142)
