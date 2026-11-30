# An extremal 31-point set meets every affine quartic class modulo 101

Let H be the 25 nonzero fourth powers in ℤ/101ℤ. The maximum cardinality of a four-term-progression-free set disjoint from a prescribed affine image of H is **30**. Thus every progression-free 31-point set meets each of the 404 distinct affine images. Some intersections have just one point. This is a computer-assisted result. Lean proves the attaining example and the reduction to an explicit finite exclusion. A separate Lean executable has now checked the complete finite exclusion against the certified root table.

## Full certificate replay

The Lean reader accepted all 97,741 words for each of the three possible anchors. Its checks covered 9,627,294, 7,566,238 and 6,050,902 terminal bounds respectively, for 23,244,434 leaves in all. It also rejected a damaged certificate, a duplicate word and a catalogue with missing entries. The inference from a complete checked catalogue to the sharp maximum of 30 has a separate ordinary-kernel proof. The full numerical forest ran through the Lean executable. An ordinary-kernel replay of every concrete leaf remains open. [Formal inference](lean/LivroDeCoberturaQuartica101.lean) · [Lean reader](CheckEmptyQuartic101.lean) · [Receipts and controls](forest-run.txt)

Run `python3 verify.py /path/to/formal-conjectures --quartic-forest all` with Lean 4.33.1 and the pinned project identified below. This rebuilds the mathematical dependencies, runs the small control and streams all three regenerated catalogues through Lean. Use `--quartic-forest control` to run only the positive and negative controls after the proof build.

## Lower bound

In the coordinates where the forbidden class is 8H, the following 30 sites work.

```text
0 2 6 7 9 11 14 17 19 23 30 31 33 37 38 50 56 64 65 70 71 76 78 79 80 83 84 87 89 100
```

Adding 66 yields a free 31-point set whose only site in 8H is 66. The witness comes from the thirteenth previously published affine representative. The ordinary kernel checks both cardinalities, progression avoidance and the intersection. [Previously published representatives](https://github.com/igor9silva/open-math-agents/blob/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101/Representantes101.lean)

## Exhaustion of the upper bound

Use an affine change of coordinates to make the forbidden class 8H. Any 31-point counterexample has at most one point at zero, so one of H, 2H and 4H contains at least ten of its points. Multiplication by 16 acts as a 25-cycle on each class. Record the complete intersection with the chosen class as a binary word in this cyclic order, and choose its least rotation. An internally free word can have any weight from 10 through 15. The ordinary kernel proves that excluding all such anchored sets gives the maximum 30 and the intersection property for every affine copy.

| Weight | Rotation-minimal internally free words |
| ---: | ---: |
| 10 | 47,907 |
| 11 | 33,134 |
| 12 | 13,644 |
| 13 | 2,818 |
| 14 | 232 |
| 15 | 6 |

All 97,741 words were tested in all three classes. The search allowed every site of the two other classes and zero. A compatibility graph gives an upper bound on the size of a possible extension by graph colouring. Adding a point updates the graph using all four-term progressions through the chosen points. The 293,223 anchored searches visited 71,214,309 nodes and found zero completions of size 31. A positive control recovered a 30-point completion and independently checked every ordered pair of its sites.

The root list agrees bit for bit across all 128 pages of the published Lean bitmap for rotation-minimal words of weight at least ten. The theorem `inTab10` puts the word of every eligible set on these pages. The complete search over extensions is currently executable evidence. [Certified bitmap](https://github.com/igor9silva/open-math-agents/blob/b6fd57aff2f1e627500e1446eabaf8266a9d46c9/research/erdos142/cyclic101-packed-certificates/lean/TabelasDePalavrasCanonicas.lean) · [Formal coverage theorem](https://github.com/igor9silva/open-math-agents/blob/b6fd57aff2f1e627500e1446eabaf8266a9d46c9/research/erdos142/cyclic101-packed-certificates/lean/TodasAsPalavrasMinimas.lean)

## Cross-checks

A separate enumeration specialized to zero present and ten points in each of H, 2H and 4H processed 130,752 rotation-minimal ten-point words, retained 47,907 eligible roots and found zero completions in 21,195,843 search nodes. A brute-force control on a smaller domain gave 113 solutions. For the specialized root 2253717, a SAT solver independently produced a 2,604-action refutation of 1,915 clauses. The executable checker from Lean's standard library accepted it and rejected it on a nearby satisfiable formula. That control has counts (10,7,12,0) and contains zero. The SAT encoder is provided as Python source.

## Reproduction

Python 3.10+ and a C++17 compiler suffice to repeat the full search. The script regenerates the starting catalogue and stores resumable per-part results under a source fingerprint.

```sh
python3 replay_avoid.py results --jobs 2
c++ -std=c++17 -O3 -I . three_tens.cpp -o three-tens
./three-tens 0 1
```

To repeat the catalogue comparison, save the linked `TabelasDePalavrasCanonicas.lean` alongside these files. The script verifies its digest and compares every bit.

```sh
c++ -std=c++17 -O3 necklaces.cpp -o necklaces
./necklaces list > words.txt
python3 compare_catalogue.py words.txt TabelasDePalavrasCanonicas.lean
```

For the ordinary proofs, use Lean 4.33.1 and a built formal-conjectures checkout at `9097e2f90e66`. The verifier rebuilds the listed modules in a fresh directory, checks the source hashes and replays each module in the kernel.

```sh
python3 verify.py /path/to/formal-conjectures --jobs 2
python3 root_cnf.py negative.cnf positive.cnf
lean -j 1 --run CheckQuarticLRAT.lean negative.cnf fixed2253717.lrat
```

The proof of the finite intersection property uses the dedicated search above and does not assume the sixteen-class classification. Halbeisen and Halbeisen studied progression avoidance in cyclic groups. TheoremDB records the unrestricted order-101 finite problem. Historical priority of the quartic intersection property is unestablished. Erdős #142 asks for an asymptotic formula in intervals. [Halbeisen and Halbeisen, 2005](https://doi.org/10.4171/EM/16) · [TheoremDB P2622](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)
