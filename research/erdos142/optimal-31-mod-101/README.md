# Optimal four-progression-free sets modulo 101

There are **16 affine classes** of 31-point subsets of ℤ/101ℤ with no four-term arithmetic progression of nonzero step. The complete C++ enumeration gives this classification. Lean verifies explicit representatives, their inequivalence, their orbit sizes and their minimum window lengths. The classification has one remaining finite completeness premise in Lean.

The earlier package established the maximum cardinality 31, using two exhaustive programs for the upper bound. At size 31, one enumerator has completed all four cases below. A second implementation uses a different branching method and can be run from this directory. Its raw-witness audit checks each completed slice against the predicted multiset.

This is a finite contribution to the Left to Solve research on Erdős #142. The definition of the interval extremal number is the one in the [pinned formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean). The [original project discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7253744616) contains the earlier result modulo 101. [PR #77964](https://github.com/lefttosolve2/open-math-agents/pull/77964) contributes a general cyclic-window inequality to the original repository.

## What Lean proves

- Every representative has 31 points and avoids all four-term progressions with nonzero difference. A normalized fourth central moment takes 16 different values. The trivial stabilizer theorem from the [previous package](../local-exchanges-and-blocks/README.md) gives **10,100 different images per representative**. The kernel therefore proves the existence of **161,600 different examples**. See `Representantes101.lean` and `Orbitas101.lean`.
- Minimum interval widths under arbitrary invertible affine maps are 76 for three representatives, 79 for four, 80 for six and 81 for three. Both directions of every width claim are in `Larguras101.lean`.
- The complete one-point exchange table for each representative is in `TrocasClasses101.lean`. For each of the 1,120 representative/outside-point pairs, two explicit progressions certify every excluded deletion. Every allowed replacement gives an affine image of a certified representative. In particular **70,700 different examples admit no single-point exchange**, proved in `FamiliaRigida.lean` independently of global completeness.
- For every set of 31 residues, at least one sum has five unordered representations by distinct points. A stronger energy argument proves that either some sum has at most one such representation or some sum has at least six. This holds for arbitrary 31-point sets and is proved in `Centros31.lean`. The affine normalization and conditional classification theorem are in `Normaliza31.lean`.
- For all natural numbers n, **31 r₄(n) ≤ r₄(101(n−1)+76)**, with truncated subtraction on naturals. More generally there is an explicit table h(t) for every t from 0 to 101 such that

  **(31−h(t)) r₄(q) + h(t) r₄(q+1) ≤ r₄(101q+t)** for all q.

  For each t the proof constructs a 31-point support attaining that overlap. The full table, including the small q cases, is checked in `Perfil101.lean`. Optimality of each prefix entry across all sixteen orbits is separately checked by two Python computations in `PerfilJanelas101.py`. The fixed-support extremum is proved in `Fibras101.lean` using [Connor Anderson's arbitrary-radix fiber theorem](https://github.com/connoranderson/open-math-agents/tree/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic).

All named Lean results above use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The unrestricted upper bound 31 and the absence of further affine classes still use external finite searches.

## Exhaustive classification at size 31

Count pairs of different marks with a common midpoint. A 31-set has 465 unordered pairs and 101 possible midpoints, so some midpoint supports at least five pairs. Translate a midpoint to zero, then scale one pair to ±1. For a collection of t opposite pairs take the minimum radius mask among the t choices for that scale. For exact-maximum cases enforce the cap at every midpoint. In the last case choose any eight pairs and impose no cap.

| Maximum number of pairs at a midpoint | Admissible anchored cores | Canonical cores | Extension nodes | Normalized occurrences | Affine classes |
|---|---:|---:|---:|---:|---:|
| 5 | 128,106 | 25,622 | 20,320,865,288 | 0 | 0 |
| 6 | 808,602 | 134,799 | 5,878,511,549 | 0 | 0 |
| 7 | 3,482,353 | 497,479 | 971,664,873 | 0 | 0 |
| At least 8 | 9,812,792 | 1,226,688 | 192,207,582 | 232 | 16 |

The first program visits 27,363,249,292 extension nodes in total. Independent Python checks enumerate all 10,100 images of each reported representative, test each representative directly against every starting mark and nonzero step, and reconstruct all 232 rooted occurrences. The second C++ program instead partitions into maximum 5, maximum 6 and at least 7. It rebuilds the compatibility graph at internal nodes and reports each raw witness. Its comparison therefore expects 1,222 raw rooted occurrences. See `registros/auditoria-todas.log` for the first audit.

In the graph with one-point replacement as adjacency, a direct labeled traversal finds 70,700 singleton components, 10,100 components with two vertices and one edge, and 10,100 components with seven vertices and eleven edges. Among the 30-subsets obtained by one deletion, 4,767,200 have one completion to size 31 and 121,200 have two. These graph counts combine the verified exchange table with the Python traversal. The proof of isolation for the 70,700 sets is wholly in Lean.

## Reproduction

Use Lean 4.33.1 and formal-conjectures at the commit linked above, with the build cache for its pinned Mathlib. Keep this directory next to `local-exchanges-and-blocks`. The verification script builds the required earlier modules, authenticates Anderson's three source files and checks each new module with Lean and the separate `leanchecker` executable. The GitHub checkout contains the two directories on the same branch. The local ZIP has the same structure.

```sh
sh verifica-classes.sh /path/to/formal-conjectures /path/to/objects
```

To reproduce the finite enumeration, use a C++17 compiler with 128-bit integers, and Python 3.10 or later. The number of CPU threads can be changed. Each search may take several hours. To validate only the existing output and positive examples, run the Python checks directly against `registros/classe-*.log`.

```sh
c++ -std=c++17 -O3 -pthread Classes101.cpp -o classes101
mkdir -p replay
for t in 5 6 7; do ./classes101 31 "$t" max 4 0 -1 > "replay/classe-$t.log"; done
./classes101 31 8 atleast 4 0 -1 > replay/classe-8.log
python3 ConfereClasses.py replay/classe-*.log
python3 TrocasClasses.py replay/classe-*.log
python3 PerfilJanelas101.py replay/classe-*.log
c++ -std=c++17 -O3 SegundaBusca101.cpp -o segunda101
python3 RepeteClasses.py ./segunda101 replay/segunda --jobs 4
python3 ConfereSegunda.py replay/segunda replay/classe-*.log
```

Passing `--partial` to the last command reports precisely which portion of the independent search has been compared. Its default requires all 147 slices. In both programs a progression uses four residues a, a+d, a+2d, a+3d modulo 101, where d is nonzero. Run Python with assertions enabled.

## Comparison with prior work

[TheoremDB P2622](https://theoremdb.org/statements/P2622/) records this particular finite problem, with earlier numerical bounds. [Halbeisen and Halbeisen](https://doi.org/10.4171/EM/16) treat the modular progression hypergraph. [Elsholtz, Klahn and Lipnik](https://arxiv.org/abs/2211.02588) study progression-free digit sets and several smaller prime moduli. We found no previous classification of these sixteen classes in the sources checked. Historical priority remains open. [Erdős #142](https://www.erdosproblems.com/142) asks for asymptotics of the unrestricted interval function.
