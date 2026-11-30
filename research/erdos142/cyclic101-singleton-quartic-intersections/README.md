# Thirty-point sets outside a quartic class and their extensions modulo 101

Let H be the subgroup of 25 nonzero fourth powers in the field of order 101, and set Q = 8H. A set is free if it contains no four-term arithmetic progression of nonzero step. The previous census showed that 30 is the largest possible size of a free set disjoint from Q. Here we count the sets attaining that bound and determine every possible addition. An invertible affine map carries these assertions to any prescribed affine image of H. [Earlier maximum and proof reduction](https://github.com/igor9silva/open-math-agents/tree/bc61e8c8cf8211e7f545dc6dcd13d397e62e5c9d/research/erdos142/cyclic101-avoiding-a-quartic-class)

| Condition with Q fixed | Number of distinct sets |
| --- | ---: |
| 30 points outside Q, free | 1,225 |
| Among those, no available addition anywhere in the field | 1,175 |
| Among those, exactly one available addition | 50 |
| 31 points, free, with exactly one point in Q | 50 |
| The unique intersection point is the prescribed point 8 | 2 |

The fifty additions all lie in Q. Removing the unique point of Q and restoring it give inverse bijections between the last two families of size 50. For each of the 25 possible intersection points in Q there are two sets. All fifty sets belong to the affine class of the thirteenth previously published representative (index 12 with zero-based numbering). The two normalized lists are in the search receipts. [Singleton census](singleton-census.json) · [Thirty-point representatives, orbit sizes and restorations](maxima30-census.json) · [Earlier sixteen representatives](https://github.com/igor9silva/open-math-agents/blob/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101/Representantes101.lean)

## Two exhaustive counts

With zero outside the four multiplicative classes, a 30-point set disjoint from Q places at least ten points in H, 2H, or 4H. The same holds for a 31-point set meeting Q just once. At one of those three classes, specify the complete intersection and rotate it to its least word under multiplication by 16. There are 97,741 internally free eligible words. Both computations use the same anchored starting catalogue, progression geometry and graph-colouring routines. They branch on different objects and use different enumeration code. [Catalogue comparison with the certified Lean bitmap](https://github.com/igor9silva/open-math-agents/blob/bc61e8c8cf8211e7f545dc6dcd13d397e62e5c9d/research/erdos142/cyclic101-avoiding-a-quartic-class/catalogue-comparison.json)

* The singleton search fixes each possible intersection site and enumerates its extensions to size 31. Across 193 parts it visited 600,043,095 search nodes for 6,625,162 eligible choices of site and anchor. Its 3 terminal occurrences yielded two distinct sets after multiplication by the fourth power sending the exceptional point to 8. Each has 25 distinct dilations. [Enumerator](one_quartic.cpp) · [Partition receipts](singleton-parts.json)
* The complement search allows all points outside Q. It branches on including or excluding a site and records every free set of size 30. Across 127 parts and 256,593,361 search nodes it found 93 terminal occurrences, giving 49 distinct orbits under the 25 fourth-power dilations. An independent Python audit expanded every orbit, enumerated all 5,050 distinct progression edges, and checked all 71 possible additions to each labelled set. The restored sets agree exactly with the separate singleton census. This also supplies a second exhaustive exclusion of 31 points outside Q, since deleting one point of any such set would produce an extendible 30-point set. [Enumerator](empty_maxima.cpp) · [Partition receipts](maxima30-parts.json) · [Independent check](audit_empty_maxima.py) · [Audit totals](maxima30-audit.json)

## Two singleton intersections identify one set

Write a quartic template as a translate of one of H, 2H, 4H and 8H. Of the 6,464 pairs formed by the sixteen earlier representatives and 404 templates, two intersections have size one. Both arise from representative 12. It meets H+2 at 33 and 2H+78 at 36. Every other pair has at least two common points. [Formal finite check](lean/DuasIntersecoesSomente101.lean) · [Independent affine audit](affine-audit.json)

These two templates determine a graph on the 404 templates. Each affine placement of representative 12 joins its two singleton templates. The graph has 10,100 distinct undirected edges and 50 neighbours at each vertex. To see the labels explicitly, write u in 2^j H. Under x ↦ ux+v the two template centres become 2u+v and 78u+v, in slope classes j and j+1 modulo four. Only one orientation advances the class by one. The centre difference 76u then recovers u and either centre recovers v. The two distinguished sites are 33u+v and 36u+v, so every ordered pair of distinct field elements occurs once. The exhaustive singleton result shows that any two distinct prescribed templates can simultaneously have singleton intersection with at most one free 31-point set. [Graph audit](audit_singleton_graph.py) · [Counts and affine parameters](graph-audit.json)

## Lean and reproducibility

Lean 4.33.1 verified the 50 explicit sets, their sizes and freeness, the two distinct normalized examples, the finite template table for the sixteen representatives, and the proof reducing unrestricted singleton classification to the stated finite search. The complete finite enumerations use C++ and the labelled-set audits use Python. The classification of arbitrary inputs still depends on the exhaustive searches. [Fifty examples and lifting theorem](lean/CinquentaModelosDeUmQuarto101.lean) · [Reduction to heavy anchors](lean/AncorasDeIntersecoesRaras101.lean)

To reproduce the searches with Python 3.10+ and a C++17 compiler, run the following in a fresh directory containing the package. The enumeration drivers save resumable per-part receipts and bind them to their source fingerprints.

```sh
c++ -O3 -std=c++17 necklaces.cpp -o necklaces
./necklaces list > words.txt
python3 one_census.py words.txt singleton-results --parts 193 --jobs 2
python3 census_empty_maxima.py words.txt complement-results --parts 127 --jobs 1
python3 audit_singletons.py lean/Representantes101.lean --census-dir . --words words.txt
python3 audit_empty_maxima.py . words.txt
python3 audit_singleton_graph.py .
```

With a built formal-conjectures checkout at `9097e2f90e66`, the following verifies the pinned Lean sources in a fresh directory and independently replays their declarations.

```sh
python3 verify.py /path/to/formal-conjectures --jobs 1
```

Halbeisen and Halbeisen studied progression avoidance in finite cyclic groups. TheoremDB records the unrestricted finite problem. The fixed-quartic counts refine the previously published order-101 data. Historical priority for these counts remains unestablished. The interval asymptotic in Erdős #142 remains open. [Halbeisen and Halbeisen, 2005](https://doi.org/10.4171/EM/16) · [Finite question P2622](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)
