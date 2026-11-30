# Four-term-free digits modulo 10,201

There is a set of 970 ordinary representatives in [0,7650] with no nonconstant four-term progression modulo 10,201. Consequently every positive integer t satisfies

    r₄(10201(t−1)+7651) ≥ 970 r₄(t).

Here r₄(N) is the maximum size of a four-term-progression-free subset of [1,N]. Applying the earlier 31-digit bound twice gives the coefficient 961 at the very same endpoint. Its digit set is the Cartesian product in base 101 of the 31 digits in [0,75]. The compact witness improves this specific coefficient by nine. No optimum for the interval or cyclic group is asserted. [Earlier 31-digit bound](https://github.com/igor9silva/open-math-agents/blob/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101/TransferenciaClasses.lean) · [Erdős #142](https://www.erdosproblems.com/142)

| Number of digits | Support of the ordinary representatives | How the set was found | Lean proof |
| ---: | --- | --- | --- |
| 970 | [0,7650] | Local exchanges from the shortest two-digit product, with all points confined to this interval | [Compact witness](lean/ProdutoCurto10201.lean) |
| 976 | [0,8465] | An affine image of a full 31-by-31 product with 15 extra points and no deletions | [Product extension](lean/ProdutoEstendido10201.lean) |
| 992 | [0,9232] | Local exchanges starting from the product extension | [Larger witness](lean/ConjuntoAmplo10201.lean) |

Each row gives a uniform inequality with its own width W and count c, namely r₄(10201(t−1)+W) ≥ c r₄(t). These are finite constructions. Asymptotic lower bounds using sphere constructions and polynomial progression avoidance are studied separately in the literature. The cyclic extremal number α(n,r) is defined by Halbeisen and Halbeisen. [Kevin O'Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/abs/0811.3057) · [Lorenz and Stephanie Halbeisen, *Avoiding arithmetic progressions in cyclic groups*](https://user.math.uzh.ch/halbeisen/publications/pdf/colmar39.pdf)

## Constructing the product extension

Write each point as c+101h with c,h in [0,100]. Begin with two of the 31-point cyclic witnesses. For a missing low digit x, enumerate all low four-term progressions in which x is the only missing digit. Write their terms as a+id=cᵢ+101wᵢ. If x=cⱼ and the proposed high digit there is y, an extension with high step e would use high digits y+(i−j)e+wᵢ−wⱼ at the other three positions, modulo 101. This tests all 101 possible values of e. Reversing the progression allows testing just low steps 1 through 50.

For the indicated pair of digit sets and scale, this procedure identifies 15 possible additions. Scanning their union with the product verifies that all 15 can be included simultaneously. Their low digits lie outside the original 31. The records include the complete point lists, the two supports of the original product, all 15 additions and the affine normalization used to obtain the ordinary representatives. [Point lists](witnesses.json) · [Construction](lift.py) · [31-digit source masks](representatives.json)

## Verification

The Lean proof checks all 10,200 nonzero steps, including multiples of 101. For each step, intersecting four cyclic shifts gives the starting positions of all progressions. The kernel proves that each intersection is empty, counts the occupied positions, and derives the interval bounds from the periodic digit theorem. A second program recomputes every progression from ordered pairs of actual points and verifies that the stored points agree with the exact Lean numerals. The independent check of the 976-point construction also rebuilds the product and its 15 additions. [General verified test and transfer theorem](lean/RotacoesCiclicas.lean) · [Arithmetic check](verify_points.py)

Run the following from this directory with Python 3.10 or later. For the kernel replay, use the project's built formal-conjectures checkout at commit 9097e2f90e66 and Lean 4.33.1, with its bin directory on PATH. The verifier compiles all supplied modules in a fresh directory and replays each one with LeanChecker.

    python3 verify_points.py
    python3 verify.py /path/to/formal-conjectures --jobs 1

To regenerate the product example, run the following command. The exploratory exchange program accepts a whitespace-separated point list and writes the best witness it found to a separate file. The original ordered-pair check runs again on every improved witness. The proofs and point-list checks above reproduce the results without any search.

    python3 lift.py --scales 100 --top 75 --out product.json
    c++ -O3 -std=c++17 exchanges.cpp -o exchanges

Invoking the exchange program without arguments lists its parameters. The three stored point lists and their proofs are sufficient for every bound in the table.
