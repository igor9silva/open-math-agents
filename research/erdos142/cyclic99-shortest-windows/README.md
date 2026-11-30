# Shortest windows for four-term-progression-free subsets modulo 99

Let C(w) be the largest size of a subset of {0,…,w−1} containing no progression a, a+d, a+2d, a+3d modulo 99 for any nonzero residue d. This convention includes the steps of order three. Translation covers intervals with any other origin. The finite window problem distinguishes the width of a digit construction from its period. [Halbeisen and Halbeisen, *Avoiding arithmetic progressions in cyclic groups*](https://user.math.uzh.ch/halbeisen/publications/pdf/colmar39.pdf) · [Erdős #142](https://www.erdosproblems.com/142)

## Extremal windows

The complete window search finds 58 as the first width attaining 28, and 62 as the first attaining 29. At each of these widths there are exactly two normalized sets of the indicated size. They are reflections of one another, so each minimum-width family has one affine type modulo 99. The search covers every width through 67. The first width attaining 30 is **67**. [Full profile and witnesses](widths.txt) · [Two width-58 placements](optimal58.txt) · [Two width-62 placements](optimal62.txt)

The two sizes have different optimal shapes. Fix the smaller bit mask at each width, call their sets A and B, and compare uA+v with B using all 5,940 invertible affine maps modulo 99. At most 16 of the 28 points survive. Exactly four maps attain 16, with (u,v) equal to (1,2), (59,3), (59,45) and (86,54). Passing from a shortest 28-point shape to a shortest 29-point shape therefore requires at least 12 deletions and 13 additions, allowing an arbitrary affine change first. The list of checked data includes the transformations. [Numerical profile and overlap](evidence.json)

The 28- and 29-point cyclic examples give unconditional interval lower bounds for every positive integer t. These two inequalities have ordinary Lean proofs. [Interval theorems](lean/DoisIntervalosCurtos99.lean) · [Kernel replay](ordinary-kernel.txt)

* r₄(99(t−1)+58) ≥ 28 r₄(t).
* r₄(99(t−1)+62) ≥ 29 r₄(t).

## Two ways of checking the upper bounds

For any residue group, the window capacity can rise by at most one when the interval grows by one place. A strict increase forces both endpoints to be present because omitting either endpoint would put the entire set in a shorter window. Each translated subinterval also obeys its own capacity. These facts give bounds for every prefix count. [Ordinary Lean proofs](lean/PrefixosDasJanelasCiclicas.lean)

The first algorithm computes capacities in increasing width. At each width it looks for an increase above the preceding maximum, fixes both endpoints, and recursively chooses the remaining points in order. A shorter-window capacity bounds the distance between two chosen positions whose ranks are known. Any progression that would be completed by one more digit removes that candidate. An independent upper bound partitions the remaining sites into windows of at most 16 positions and uses the exact capacity of each bit mask in its window. At an increase the displayed set witnesses the lower bound. At a plateau the search excludes every increase. The normalized shape counts use a second pass that enumerates every terminal configuration. [C++ window search](width_profile.cpp) · [Independent witness and orbit audit](audit_optimal.py)

The second algorithm builds a Boolean satisfiability problem. It defines progressions from ordered pairs, represents each prefix cardinality by Boolean variables, and includes the shorter-window bounds already verified at previous widths. At an increase, the witness and the one-point growth bound suffice. At a plateau, CaDiCaL supplies an LRAT refutation. Lean's standard LRAT checker has replayed the successive plateau certificates needed for every capacity through width 62. An extra refutation can exclude all solutions except the listed tight models. The evidence file gives the completed model refutations, their sizes and their hashes. The Python translation from finite sets to clauses is audited separately from the Lean theorem for LRAT soundness. A complete ordinary-kernel proof of the capacity table would still require linking the clause encoding and its concrete certificates to the extremal statement inside Lean. [Encoder and verifier](verify_profile.py) · [Lean LRAT reader](CheckWindowLRAT.lean) · [Replay evidence](evidence.json)

The final plateaus can also be replayed as sixteen disjoint SAT cases per width. The four selector sites take all possible patterns, and each individual branch has a separate LRAT certificate. [Partitioned replay](partitioned_tail.py)

## Reproduce the results

Run `python3 reproduce_windows.py` with a C++17 compiler supporting unsigned 128-bit integers. It checks the numeric witnesses directly, independently reconstructs all capacity upper bounds up to the recorded width, enumerates the listed tight windows and verifies their affine types. Pass `--upto 32` for a short run. To regenerate certificates and replay them, add `--lrat --solver /path/to/cadical --lean /path/to/lean --certificate-dir /path/to/checkpoints`. Individual upper-bound certificates can be hundreds of megabytes. [Driver](reproduce_windows.py)

For the mathematical Lean modules, run `python3 verify.py /path/to/formal-conjectures --jobs 1` with the Lean 4.33.1 toolchain's `lake` in your path and the built checkout below. The package includes its complete local source closure. Bit mask x encodes precisely the nonnegative integers j with bit j of x equal to one. The input table has columns for width, capacity, a witnessing integer mask and the number of nodes of the original search. The window results give finite information in a fixed cyclic group. The asymptotic question in Erdős #142 remains open. [Pinned formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source hashes](modules.tsv)
