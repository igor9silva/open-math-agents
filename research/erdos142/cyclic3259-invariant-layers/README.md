# Four-term progressions in three and five layers over the field of 3,259 elements

The maximum in the order-181-invariant three-layer problem is **1,088**. Four explicit five-layer digit sets give interval inequalities, including **r₄(16,295(t−1)+16,138) ≥ 1,649 r₄(t)** for every positive integer t. Here r₄(N) is the largest cardinality of a subset of {1,…,N} free of four-term progressions with positive step.

## The three-layer maximum

Write F = ℤ/3259ℤ and C = ℤ/3ℤ. A progression has four sites in F × C with the same step (q,t), where at least one coordinate of the step is nonzero. This includes the vertical case in which the first and fourth sites coincide. By the Chinese remainder theorem, the additive group is cyclic of order 9,777.

Consider sets A such that, in each layer c ∈ C, membership of (x,c) depends only on x¹⁸¹. Each nonzero orbit has 181 elements. The residue 0 can be selected independently in each layer, subject to progression avoidance. For this family, `MaximoInvariante1088.lean` proves the exact maximum. The example attaining it takes the sixth powers, including 0, in two of the three layers.

The proof uses fifteen explicit horizontal progressions to show that all the nonzero sites in one layer share the same value of x⁵⁴³. Each such level set contains at most three orbit labels. Normalize a full layer to contain the 543 nonzero sixth powers. To place one nonzero orbit in each of the other two layers, there are 18² ordered choices. The table supplies an actual progression for 318 of them. The six compatible choices use distinct labels from the three sixth-power orbits, whose indices are 0, 6 and 12 with primitive root 3. This bounds the total number of nonzero orbits by six. At most two copies of zero can be selected, giving 6·181+2 = 1,088.

The ordinary Lean kernel verifies the finite obstructions, the converse for the six choices, the upper bound and the attaining example. A separate Python census enumerates 86³ = 636,056 ordered triples of individually eligible layers. It finds 50,155 free triples, 720 maximizers and 13 orbits of maximizers under common dilation and permutation of the three layers. The counts of maximizers and their orbits are computational.

In the unrestricted cyclic problem a previously verified example has 1,104 sites. The invariant maximum therefore gives a precise obstruction to constructions that preserve the order-181 multiplicative symmetry. [Unrestricted example and Lean proof](https://github.com/igor9silva/open-math-agents/tree/d1e19d49b95cfc5d4dc0e0f9d69d28ed347d80ed/research/erdos142/cyclic9777-exception-windows)

## Four interval inequalities

Each row represents K digits in [0,W−1] modulo 16,295. The Lean proof excludes four-term progressions at every nonzero cyclic step and gives r₄(16,295(t−1)+W) ≥ K r₄(t) throughout t ≥ 1.

| K | W | Sites beyond three copies of the 544 base residues |
| ---: | ---: | ---: |
| 1,632 | 9,724 | 0 |
| 1,634 | 11,450 | 2 |
| 1,646 | 13,992 | 14 |
| 1,649 | 16,138 | 17 |

Before the final affine placement, the construction selects exactly three of the five lifts of every element of {3x⁶+400 mod 3259 : x ∈ F}. For the largest set a unit multiplier of 3,863 and a translation put the digits in [0,16,137]. The four rows are lower bounds. Their optimal widths and sizes remain open.

## Reproduction

Run `python3 audit.py` with Python 3.10 or later. It checks the orbit table, all six compatible choices, the digit sets against their Lean literals, every ordered pair of distinct selected sites, and the three required lifts after undoing the affine maps.

With Lean 4.33.1 and a built formal-conjectures checkout at commit `9097e2f90e66`, the following command checks all source hashes, rebuilds the Lean modules in dependency order, and replays each compiled module in the ordinary kernel.

```sh
python3 verify.py /path/to/formal-conjectures --jobs 2
```

The two finite enumerations can also be run independently.

```sh
python3 check_symmetric.py
c++ -std=c++17 -O3 symmetric_layers.cpp -o layers
./layers maximum-points.txt
```

The Python output can be compared with `censo-181.json`. The C++ enumeration quotients by layer permutations and finds 123 unordered maximizing triples.

## Prior work and scope

Herwig, Heule, van Lambalgen and van Maaren used the prime 3,259 for a six-colour construction in Table 3 of their 2007 paper. The results here concern the exact capacity of one symmetry class, the six compatible pairs and the four displayed interval inequalities. A literature search did not establish historical priority or a record for these finite sets. Erdős #142 still asks for an asymptotic formula. [Herwig et al., Electronic Journal of Combinatorics](https://doi.org/10.37236/925) · [Original question](https://www.erdosproblems.com/142)
