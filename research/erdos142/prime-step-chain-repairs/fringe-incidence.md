# How several steps constrain the same two fringes

Let a marked set H in [0,N) intersect every p-term arithmetic progression of the steps being tested. Write N=p(p−1)+j and assume 1≤j≤S<p. Put T=(S−1)p+j, W=p(p−S), and suppose T≤W. Thus N=W+T. The marked ends are L=H∩[0,T) and R=H∩[W,N). A pair (x,y) supports d when its positive difference is a multiple of d and y−x≤pd. All of the statements below are finite. They use the physical positions of the marks.

## A lower bound with multiplicity

Suppose H hits step 1 and every step d=p−s with j<s≤S, and |H|≤p+j−2. One then has

    Σ (x,y)∈L×R  #{s : j<s≤S and (x,y) supports p−s}  ≥  (S−j)(S−j+1)/2.

Indeed, for a single s the two ends at that step start at 0 and pd and each has length (s−1)p+j. The left end contains s−1 disjoint unit-step progressions of length p. The ordered matching leaves at most j−1 of its marks unmatched, hence supplies at least s−j pairs. These pairs belong to the same larger rectangle L×R for every s. Summing gives the inequality. Each end has at most S+j−2 marks, because its complement contains p−S disjoint unit-step progressions. [Band incidence theorem](lean/IncidenciasEntreAsBordas.lean) · [Size of each fringe](lean/DensidadeDasIncidenciasNasBordas.lean)

In the full rectangle [0,T)×[W,N), the corresponding sum is at most (S−j)T(⌊T/(p−S)⌋+1). For each left site there are at most ⌊T/d⌋+1 right sites in its residue modulo d. Thus along j=o(S), S=o(p), the mean number of supported steps per marked pair is at least 1/2−o(1), and its ambient mean tends to zero. The Lean files verify the finite inequalities. They also prove explicit uniform bounds of 1/18 from below for marked pairs when 2j≤S and 3S/p from above for ambient pairs when 2≤S≤p/2. The estimates apply to marks distributed among arbitrary columns. [Ambient count](lean/DensidadeDasIncidenciasNasBordas.lean) · [Uniform mean bounds](lean/ConcentracaoDosParesNasBordas.lean)

For example take p=1009, j=2, S=20 and the multiples of p in [0,N). They meet the unit step and every step in the tested band, since multiplication by any of those steps permutes the residues modulo p. The 400 marked pairs support 207 incidences. The 367,603,929 ambient pairs support 5,464,020. The difference between these means is about a factor of 35. This grid misses some progressions of step p. [Reproducible finite audit](verify_incidence.py)

## How many different pairs are needed

Let D be any chosen set of prime steps d with p−S≤d<p−j and 2d>p. Unit-step coverage, coverage of D and the same budget imply

    2 × #{(x,y)∈L×R supporting some d∈D} ≥ Σ d∈D (p−j−d).

A pair supporting two distinct such primes d,e has difference exactly de. In the representation y−x=dq, divisibility by e forces e to divide q, and 1≤q≤p<2e forces q=e. A third distinct prime cannot divide de. Thus these sums also force genuinely different pairs. [Prime-step theorem](lean/ParesParaPassosPrimos.lean)

When 2S²<p the same distinct-pair inequality holds for **every** choice of steps in the band, including composite steps. Write y−x=(p−a)(p−b) for any supported factorization. The end locations give 0≤a≤S and 0≤b≤2S. Since ab<p, reducing the difference modulo p determines ab. The difference then determines a+b, hence the unordered pair {a,b}. For p=101, j=2, S=6, the sites x=475 and y=9595 support the two composite steps 95 and 96. Taking D to be the full band yields at least (S−j)(S−j+1)/4 different marked pairs. The use of nearby factor pairs is elementary. Related work of Chan studies integers with more than one factorization near their square root. [Narrow-band theorem](lean/DivisoresPertoDoQuadrado.lean) · [Chan, Finding Almost Squares II](https://arxiv.org/abs/math/0503438)

## A refinement that detects a missing step

For each d=p−s with 1≤s≤S consider the physical middle M₍d₎=H∩[N−pd,pd) and its residue image C₍d₎ modulo d. Every residue in {0,…,d−1} outside C₍d₎ must be the residue of a supporting pair in L×R. This follows by applying the exact one-step criterion in that residue and embedding the two endpoints in the larger fringes. In particular, writing E₍d₎=|M₍d₎|−|C₍d₎|, the number of different supporting **residues** for step d is at least s−j+E₍d₎ under the unit-step and budget assumptions. The exact set inclusion is valid with just coverage of d. For a set of prime directions as above, extended to d<p, even without unit-step or budget assumptions one obtains

    Σ d∈D (d−|C₍d₎|) ≤ 2 × #{(x,y)∈L×R supporting some d∈D}.

This refinement matters for 555tery's example with p=13, j=4, step 11 and marks 10,21,…,153. Take S=5. Step 11 has s=2<j and therefore contributes nothing to the first triangular demand. Its only central and paired residue is 10. The ten other residues each violate the necessary inclusion. Concentration of the pairs is a necessary condition. The missing step illustrates the gap between this average and a certificate of feasibility. Obtaining the leading constant of the unrestricted prime plateau still requires control of such exceptional steps and of the arithmetic distribution of the marked ends. [Middle-deficit theorem](lean/ExcessoCentralDeIncidencias.lean) · [555tery's construction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271126720) · [555tery's full-constraint analysis](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271331508)

The audit checks 767 affordable unit-window configurations, 320 test grids, and 63,858 short-band differences. The matching theorem used above was developed from 555tery's physical-line constructions. The contribution here is the simultaneous constraint on a common pair of fringes, including a count of distinct pairs and the central residue refinement. Historical priority for these finite statements is undetermined. [Previous collaboration record](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7272192264)
