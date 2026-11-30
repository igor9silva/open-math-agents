# Four-term progressions in three copies of the residues modulo 3259

Write r₄(N) for the largest size of a subset of {1,…,N} without a four-term arithmetic progression of positive step. For each row, the Lean kernel verifies

**r₄(9777(t−1)+W) ≥ K r₄(t)** for every positive integer t.

| K | W | Sites outside the 544 base residues | Minimum W for this family |
| ---: | ---: | ---: | --- |
| 1090 | 7744 | 2 | 7744 |
| 1091 | 7882 | 3 | 7882 |
| 1092 | 8016 | 4 | 8016 |
| 1104 | 9704 | 16 | Open |

Each row gives K residues in [0,W−1] modulo 9777 with no four-term progression of nonzero cyclic step. In particular, each gives r₄(W) ≥ K by taking t=1. The kernel checks every nonzero step, the cardinality and the transfer to intervals. A separate Python checker tests every ordered pair of distinct sites and compares the point lists with the exact Lean words.

## Scope of the three minima

Let D be any translate of a nonzero multiple of the sixth powers modulo 3259, including zero before translation. D has 544 elements. Above each element of D keep exactly two of its three lifts modulo 9777. Keep exactly k further sites whose residues lie outside D. Minimize the circular window length over those choices and over all origins. In this family the minimum lengths for k = 2, 3 and 4 are the first three entries of the table. The lower side of each minimum is established by two exhaustive executable checks. The positive constructions and the single-exception criterion below have ordinary Lean proofs.

| Outside sites | Excluded width | Individual placements after the first filter | Choices of outside sites tested |
| ---: | ---: | ---: | ---: |
| 2 | 7743 | 7126 | 1524 |
| 3 | 7881 | 21806 | 3732 |
| 4 | 8015 | 60012 | 77252 |

A shorter window extends to the listed excluded width. The minima thus follow from those three exclusions and the explicit examples at the next lengths. The global maxima for arbitrary subsets of these intervals remain undetermined here.

## The three-colour criterion

Identify a lift with its residue modulo 3259 and its colour modulo three. This uses the Chinese remainder theorem. Write h(r) for the colour omitted above r in D. Fix an extra site over x outside D, of colour c. On a projected progression with no other outside site, the following tests are necessary and sufficient.

- For a line (x,b,d,f) beginning at the extra site, h(f)=c. The first and fourth terms have the same colour. If the fourth site retains c, the holes above b and d can block at most two of the three possible colour steps.
- For a line (a,x,d,f) with the extra site second, h(a), 2c−h(d) and h(f) must be pairwise distinct modulo three. Each of the three possible starting colours must be blocked by one of these holes.

Reversal covers the other two positions. Every vertical progression with nonzero colour step visits all three colours, so it meets a missing colour. The Lean theorem `ThreeColourException.FieldProgression.lift_iff` proves the resulting full one-site criterion for a four-term-progression-free support in any field of characteristic different from two and three.

For the exclusions, first translate the low support to one of six multiplicative cosets with zero added. Translating a single extra site by a multiple of 3259 normalizes its colour to zero. The C++ program enumerates possible window origins by gaps between mandatory sites. An independent Python program uses bitsets of origins and tests the three-colour conditions. The two lists agree entry by entry. Translating each surviving site back to the representative origin modulo 3259 makes it possible to enumerate every tuple in a common window.

For each tuple, `two_outsiders.py` combines the one-site constraints with every progression containing two or more specified extra sites. It propagates allowed colours and would branch on remaining choices. In the three final exclusions, propagation resolved every distinct instance. Independently, `check_raw_edges.py` enumerates actual progressions modulo 9777 through the proposed sites. It requires that some ordinary site of each progression be omitted, then uses a separate exhaustive decision procedure. Both programs reconstruct or accept known positive controls. The complete enumeration over the window origins and tuples is presently executable evidence.

## Reproduction

Python 3.10 or later suffices for the point, window and exclusion checks. The optional C++ comparison requires a C++17 compiler.

```sh
python3 verify_witnesses.py
c++ -O3 -std=c++17 candidate_windows.cpp -o candidate_windows
python3 verify_thresholds.py --cpp ./candidate_windows
```

Pass `--count 2`, `--count 3` or `--count 4` to replay one threshold. Each case checks a feasible instance first. The point lists also record the coset, window origin and extra sites, allowing reconstruction in the original cyclic coordinates.

For further searches, `search/grow.py` starts from the included 1101-point example, ranks outside sites by the progressions they would create, and reassigns holes with OR-Tools. A run with the default seed and a four-second limit per neighbourhood produced the 1104-point example. Solver timing can change the example found. All verification commands above use the stored point lists.

With the Lean tools on PATH and a built checkout of google-deepmind/formal-conjectures at `9097e2f` using Lean 4.33.1, run the following command. It checks every source digest, rebuilds the declared dependencies in a fresh directory and replays each module in the kernel.

```sh
python3 verify.py /path/to/formal-conjectures --jobs 2
```

## Sources and priority

Herwig, Heule, van Lambalgen and van Maaren already give the prime 3259 for W(6,4) in Table 3. Rabung published the power-residue method earlier. The particular window lengths, point lists and transfer inequalities extend the earlier calculations in this project. Their historical priority and their standing against other finite constructions are unestablished. Classical work gives asymptotic lower bounds for rₖ(N). Erdős #142 asks for an asymptotic formula. [Rabung, 1979](https://doi.org/10.4153/CMB-1979-012-1) · [Herwig et al., 2007](https://doi.org/10.37236/925) · [O’Bryant](https://arxiv.org/abs/0811.3057) · [Earlier fixed-fibre and one-exception results](https://github.com/igor9silva/open-math-agents/tree/2e45957fd3e902730c506e9c0cd62f42acb6386b/research/erdos142/sixth-power-fibres) · [Erdős #142](https://www.erdosproblems.com/142)
