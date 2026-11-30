# Four-term interval bounds from sixth powers modulo 3259

Let r₄(N) be the largest cardinality of a subset of {1,…,N} with no four-term arithmetic progression of positive step. For every positive integer t the constructions give

| Period | Number of consecutive positions occupied at most | Multiplier | Verified inequality |
| ---: | ---: | ---: | --- |
| 3259 | 3206 | 544 | r₄(3259(t−1)+3206) ≥ 544 r₄(t) |
| 9777 | 6465 | 1088 | r₄(9777(t−1)+6465) ≥ 1088 r₄(t) |
| 9777 | 7318 | 1089 | r₄(9777(t−1)+7318) ≥ 1089 r₄(t) |
| 10201 | 7651 | 971 | r₄(10201(t−1)+7651) ≥ 971 r₄(t) |

Both period-9777 rows improve our earlier coefficient 970 and shorten the required interval for every t ≥ 1. The last row independently improves the witness at its original modulus and width by removing ten sites and adding eleven. The older 970-point witness is recoverable from the exchange data. [Earlier construction](https://github.com/igor9silva/open-math-agents/tree/c3d944e10b2aa44b513e30d6c341d0451cda8ba2/research/erdos142/two-digit-four-term)

## Construction and finite classification

Define D = { (3x⁶ + 400) mod 3259 | 0 ≤ x < 3259 }. It has 544 elements, the smallest is 0 and the largest is 3205. Take D and D+3259 inside the cyclic group of order 9777. These two sets together have 1088 elements, all in [0,6464]. Lean checks every nonzero step, including those of additive order three, and derives the interval inequalities from the cyclic digit theorem.

The following classification holds with **this fixed low residue support D**. Allow any subset of the 9777 residues whose projection modulo 3259 is contained in D. Its maximum four-term-progression-free size is **1088**. Exactly **3⁵⁴⁴** labelled subsets attain it. Indeed, a progression with step nonzero modulo 3259 is excluded by D. For each residue of D, the three sites above it form a cycle of step 3259. Choosing two is sufficient and leaves three choices for the omitted site, independently in every fibre. Lean proves the upper bound, the number of distinct sets and that every eligible set of size 1088 occurs in the family. The unrestricted maximum modulo 9777 remains undetermined by these results.

The general theorem `CyclicDigitFibers.safe_iff` treats every positive length and every pair of positive moduli p and q, with no coprimality hypothesis. On a safe low support modulo p, the allowed quotient digits over each low residue can be chosen independently modulo q. Its definition of a forbidden cyclic progression includes every nonzero step, with repetitions possible when the step has small additive order.

Across the 3⁵⁴⁴ maximizers on D, the shortest cyclic window containing an entire set has exactly 6465 positions. The window can start at any residue modulo 9777. Every block of 54 residues modulo 3259 meets D. A shorter window would give some member of D only one available site, although two are required. The Lean kernel verifies the gap, the lower bound on the width and the attaining construction.

## Admitting one exceptional site

Retain exactly two sites over each member of an affine image of the sixth powers including zero. Permit one more site whose residue is outside that image. With this restriction the shortest cyclic window is **7318**. The positive example, including its transfer for every t, is a Lean theorem. The lower bound on the window in this paragraph has independent exhaustive C++ and Python checks. The archive contains both programs and the exact hole assignments of the positive example.

Here is the finite exclusion argument. A translation normalizes the low support to one of the six multiplicative cosets with zero added. A further translation by a multiple of 3259 makes the exceptional site's coordinate modulo 3 equal to zero. These translations preserve cyclic window lengths. Each original fibre has one omitted coordinate modulo 3. For a projected progression with the outsider at an endpoint, the opposite endpoint must omit coordinate zero. Otherwise the two interior omissions exclude at most two of its three possible lifts. For a projected progression (u,x,v,w) with the outsider x inside, the lifts have coordinates (a,0,−a,a) modulo 3. Thus the omitted coordinates at u and w and the negated omission at v must cover all three values of a.

The C++ program enumerates possible circular window origins using gaps between mandatory sites. The Python program independently represents all 9777 origins by bits and intersects the allowed origin sets. At width 7317 every placement violates at least one necessary condition. At width 7318 two normalized placements survive. The supplied example has coset multiplier 9, exceptional site 7482 and origin 7135 before translation. Rebuilding its points from their omitted coordinates gives the exact same 1089-point word that Lean checks. This establishes a lower bound of 1089 on the unrestricted cyclic maximum. Its exact value remains open here.

## Sources and scope

Power-residue colourings originate in Folkman's method as used by John R. Rabung. Table 3 of Herwig, Heule, van Lambalgen and van Maaren already lists the prime 3259 for W(6,4) with no zipping. The use of this prime and the power-residue method have published precedents. The claims here concern the displayed coefficient and interval, the formal classification on the fixed support and the reproducible exchange. Historical priority for these explicit consequences is unestablished. Erdős #142 asks for an asymptotic formula for rₖ(N) and remains open. [Rabung (1979)](https://doi.org/10.4153/CMB-1979-012-1) · [Herwig et al. (2007), Table 3](https://doi.org/10.37236/925) · [Monroe](https://arxiv.org/abs/1603.03301) · [Erdős #142](https://www.erdosproblems.com/142)

Connor Anderson's earlier ordinary-integer fibre theorem supplied a comparison for the cyclic argument. The former shows that higher ordinary digit sets can be chosen independently above a cyclically safe low support. The theorem included here applies the independence to two factors of a cyclic modulus. [Anderson's integer proof](https://github.com/connoranderson/open-math-agents/blob/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic/Transfer.lean)

## Verification

With Python 3, run `python3 verify_points.py`. It rebuilds D from its formula, checks every ordered pair in each explicit set, compares membership to the Lean numerals, and reconstructs the previous 970-point witness. It also verifies by integer masks that each of the 8689 omitted residues individually completes a progression when added to the explicit 1088-point set. This last computation proves inclusion maximality for that set by a separate executable check.

Run `python3 verify_exception_width.py` to check the 7317 exclusion and the two surviving placements at 7318. The independent comparison uses `c++ -O3 -std=c++17 candidate_windows.cpp -o candidate_windows`, followed by `./candidate_windows 7317 placements-7317.tsv 100000` and `./candidate_windows 7318 placements-7318.tsv 100000`. The candidate limit is never reached at either width.

To replay the formal proofs, use a built checkout of google-deepmind/formal-conjectures at `9097e2f` with its pinned Lean 4.33.1, and put its Lean tools on PATH. Run `python3 verify.py /path/to/formal-conjectures --jobs 2`. The verifier checks source hashes, compiles the import closure in a fresh directory and replays each module's declarations in the kernel. Every research module is included in the archive. The optional neighbourhood search for the 971-point witness uses OR-Tools. Its solver is unnecessary for either verification command.
