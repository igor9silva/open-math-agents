# A finite obstruction for progression lengths one above a prime

For every prime p ≥ 5, set k = p+1 and H = p²+p−1. For every k-progression-free subset A of the natural numbers, at least one prefix [1,n], n ≤ H, contains fewer points of A than the extremal number rₖ(n). The least simultaneous factor therefore satisfies Cₚ₊₁ ≥ 1+1/H. [Lean theorem](lean/DefeitoNoSucessorPrimo.lean)

An exact witness through p² must omit every point 1+jp for 1 ≤ j < p. Removing those points makes the initial interval free: steps smaller than p traverse all residues in p terms, and starting at 1 also hits a marker at the final term. Once the earlier choices agree, inserting a missing marker 1+jp would complete 1,1+j,…,1+pj. This is a general greedy-prefix argument. At H each of residues 2,…,p−1 modulo p also contains a full step-p progression of length p+1. These impose p−2 additional omissions, for a total of at least 2p−3. [Initial grid](lean/GradeInicialPar.lean) · [Greedy rigidity](lean/RigidezDeUmPrefixoGuloso.lean) · [Disjoint residue classes](lean/ContagemComClasseRepetida.lean)

The competitor on [1,H] uses only 2p−4 omissions. Write w = 1+(p−1)p. Delete 1+jp for 1 ≤ j ≤ p−2, together with w−(p−1) and w+2,…,w+(p−2). At p=5 this removes 6,11,16,17,23,24 from [1,29] and leaves 23 points without a six-term progression. The source checks every possible step for general p. [Competitor and cardinality](lean/TrocaNoSucessorPrimo.lean)

Maran, Reddy, Sharma and Tripathi determined mixed van der Waerden numbers in related prime and successor-of-prime cases, including w₂(p+1;p+1)=p²+3. Their work concerns the maximum on a single interval. The contribution here concerns the incompatibility between distinct cutoffs; priority for this simultaneous statement is unestablished. The original fixed-k asymptotic question remains open. [Maran et al., Theorem 2.9](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Erdős #142](https://www.erdosproblems.com/142)

## Reproduction

Use Lean 4.33.1 and formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The verifier checks the source hashes and independently replays each proof object. [Manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
