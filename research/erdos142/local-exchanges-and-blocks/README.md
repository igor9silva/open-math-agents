# Exactly 31 residues modulo 101 can avoid four-term arithmetic progressions

In the cyclic group of order 101 the maximum size of a set avoiding a four-term
arithmetic progression with nonzero step is **31**. This is a finite
computer-assisted result. Lean checks a set of size 31 and proves the
reduction of every possible counterexample to one explicit finite search.
The exhaustive upper-bound computation runs in C++. An independent Python audit tests the search roots directly. A separate
C++ implementation also excluded every 32-set. Lean proves that every free
31-set has trivial affine stabilizer and constructs 10,100 distinct free
31-sets from a single example. The July 2026 TheoremDB record for
these exact parameters gave the interval 30 through 67.
[TheoremDB P2622](https://theoremdb.org/statements/P2622/) · [Halbeisen and Halbeisen](https://doi.org/10.4171/EM/16)

How many adjacent copies of a residue set must one test to detect every
modular arithmetic progression of length k? For k ≥ 2, the smallest universal
answer is **ceil(k/2)**. Fixing the period q gives a different answer. At
q = 101 the smallest test for lengths 99, 100 and 101 uses 50, 2 and 1 copies,
respectively. The following theorems determine the exact number for every
period and length, including the version in which rows choose their digits
independently. They apply to finite constructions for Erdős problem 142.
Its asymptotic formula remains open. [Problem statement](https://www.erdosproblems.com/142)

## Four-term progressions modulo 101

Let α be the largest number of residues modulo 101 that contain no nonzero-step
four-term arithmetic progression. The checks below concern the same finite extremum.

| Result | Verification |
| --- | --- |
| **α = 31** | Lean lower bound and normalization, exhaustive C++ upper bound, Python audit of the six-pair roots |
| 31 ≤ α ≤ 51 | Lean kernel, including the required 32-site interval upper bound |
| α ≤ 39 if r₄(140) ≤ 57 | Lean kernel verifies the implication. Cariboni's published table reports r₄(140) = 57. |
| Every free 31-set has trivial affine stabilizer | Lean kernel, with all symmetry certificates replayed |
| 10,100 distinct free 31-sets | Lean proof that all translations and invertible scalings of the witness give distinct sets |

The independent TheoremDB research packet dated 25 July 2026 records 30 ≤ α ≤ 67.
The witness and the exhaustive exclusion determine that recorded finite problem.
We did not locate a previous exact value in the sources checked. Absolute
priority remains undetermined. Elsholtz, Klahn and Lipnik also study
progression-free subsets of powers of finite cyclic groups. Their numerical
prime-parameter results reported in the abstract cover primes through 31.
[Elsholtz, Klahn and Lipnik](https://arxiv.org/abs/2211.02588). [TheoremDB P2622](https://theoremdb.org/statements/P2622/) · [Cariboni's interval table](https://oeis.org/A003003/b003003.txt) · [Halbeisen and Halbeisen](https://doi.org/10.4171/EM/16)

**Lower endpoint.** The following 31 digits lie in [0,78].

    0 4 6 7 10 12 21 22 23 25 26 28 32 33 34 37 39
    50 51 53 54 58 59 60 63 64 66 70 71 73 78

A local search minimizing the number of contained progressions produced the
witness. Lean checks every starting residue and nonzero step. An independent
Python program checks all 5,050 distinct unordered progressions. The periodic
transfer gives, for every positive n,

    r₄(101(n−1)+79) ≥ 31 r₄(n).

[Witness, transfer and affine windows](Ciclico101.lean)

**Exhaustive upper bound.** Take any 32 marked residues. Some center has at
least six unordered pairs of distinct marks at opposite offsets. The energy
proof is given below. Translate this center to zero and scale one pair to
{−1,1}. A set of size greater than 32 contains a 32-element subset. Lean
verifies that every counterexample yields a free set of size exactly 32
with ±1 marked and at least six marked pairs ±i for 1 ≤ i ≤ 50. In the same
group and using the same definition of freeness, Lean checks the example of
size 31. The theorem `exact_if_normalized_exclusion` gives the extremum
under the single explicitly stated finite exclusion carried out by the
program. [Formal reduction](Reducao101.lean) · [Energy proof](Centros101.lean)

Choose six such pairs, including ±1. There are 1,906,884 choices before
progression tests. An independent Python audit examines this entire universe.
It verifies that all 134,799 representatives used by the C++ extension
search are free and inequivalent. Their rescalings cover 808,602 anchored
choices. Each of the other 1,098,282 choices contains a directly detected
progression. In particular, a lower count caused by overlooking a core
would fail this audit. [Independent audit](Audita101.py)

For each representative, start with its twelve marked sites. A candidate
point is eligible when it creates no progression with three chosen sites.
Join two eligible points in a graph when they create no progression with
two chosen sites. Every admissible extension gives a clique in this graph.
An ordinary greedy proper coloring bounds the size of a clique. On selecting
a point, intersect the remaining candidates with its neighbors. Remove
newly incompatible edges arising from a progression containing the selected
point and an earlier chosen point. Every pair of distinct residues belongs
to six of the 5,050 distinct progressions, so these updates can be enumerated
directly. Processing the color order backwards and branching on the last
included vertex covers every clique. The initial twelve sites must gain
twenty more to reach 32. Every representative was exhausted. The search
permits any further opposite pairs and permits zero as an additional mark.

A second calculation partitions a putative 32-set by its largest number of
opposite pairs about a center. The classes with maximum six and seven give
134,799 and 497,479 representatives respectively. The third class contains
at least eight pairs and gives 1,226,688 representatives of an eight-pair
subset. All three classes were exhausted. The first two use the same extension
engine with additional bounds on center counts. The third uses the separately
implemented `Simetria101.cpp`. The uncapped six-pair search above alone
suffices for the upper bound. Both calculations use the mathematical
six-pair lemma. [Extension search](Extensoes101.cpp) · [Recorded checks and outputs](ordem-101.txt)

Reproduce the upper bound and the audit with a C++17 compiler supporting
128-bit integers, and Python 3.8 or later. The thread count is adjustable.
The last two integer arguments specify a half-open range of core indices.
The final `-1` selects the full remainder of the range.

```sh
c++ -std=c++17 -O3 -pthread Extensoes101.cpp -o extensoes101
python3 Audita101.py ./extensoes101
./extensoes101 32 6 atleast 4 0 -1
```

The partitioned cross-check can be reproduced separately.

```sh
./extensoes101 32 6 max 4 0 -1
./extensoes101 32 7 max 4 0 -1
c++ -std=c++17 -O3 Simetria101.cpp -o simetria101
./simetria101 --core 32 8
```

A second implementation independently completed the upper bound with a
different root enumeration and a different way of checking each extension.
`Simetria101.cpp` branches on including or excluding radius orbits and
rebuilds the compatibility graph at each node. It excluded unrestricted
32-sets with at least seven opposite pairs, then separately excluded all
32-sets whose maximum is six. For the latter, all 49 possible second
radii were accounted for. Both implementations report 134,799 canonical
six-pair cores and 2,631,610,351 extension nodes in capped mode. A separate
build with GCC 14.2.0 reproduced all 497,479 capped seven-pair cases.
[Full coverage of the second implementation](reconferencia-101.txt)

```sh
./simetria101 --core 32 7
./simetria101 --max-core 32 6 2 50
```

**Conditional upper endpoint.** Write s for the number of marks. Take a
nonzero step and read 140 consecutive terms in that affine order. Any
ordinary four-term progression of positions in this window has positive
step less than 101, so it would give a modular progression of marks.
Consequently each such window contains at most r₄(140) marks, counting
repeated residues at their separate positions. If one fixes a marked
starting point and sums over the 100 slopes, the count is
200 + 138(s−1). The tabulated cap of 57 implies s ≤ 40.

Suppose now s = 40. In one affine order let X and Y count the marks in the
first and second 39-site intervals. Each extends to a 140-site window by
adjoining a full period, so X,Y ≤ 17. Over all 10,100 ordered affine maps,
each position hits each mark 100 times, and any ordered pair of distinct
positions hits each ordered pair of distinct marks once. Thus

    ΣX = ΣY = 156000,     ΣXY = 39² · 40 · 39 = 2372760,
    Σ(17−X)(17−Y) = 10100 · 289 − 34 · 156000 + 2372760 = −12340.

This contradicts nonnegativity and gives α ≤ 39. At s = 39 the same test
was evaluated with every ordered pair of lengths 1,…,142 from the table,
using the smallest possible overlap of the two residual windows. All
20,164 tests give nonnegative values. These tests therefore stop at 39.
[Two-window proof](JanelaDupla.lean) · [Independent numerical checks](Verifica101.py)

**Table-free upper endpoint.** A 16-site interval contains at most ten
marks. Among masks of size ten and size nine, respectively 45 and 812 avoid
four-term progressions. Every concatenation of a free ten-mask and a free
nine-mask, in either order, contains a progression. Lean verifies these
exhaustions by kernel reduction, then proves r₄(32) ≤ 18 for the same
extremal function as the Erdős catalogue. If there were 52 marks, two
disjoint 32-site windows would have X,Y ≤ 18. Applying the same
ordered-pair count gives Σ(18−X)(18−Y) = −2352. Any larger set would
contain a 52-set. This gives α ≤ 51 with only the standard Lean axioms.
[Finite mask certificates](Certificado32.lean) · [Interval proof and unconditional upper bound](Intervalo32.lean)

**Affine symmetry.** An exhaustive search over unions of the orbits of
multiplicative subgroups of orders 2, 4, 5 and 10 gave exact maxima 30,
25, 26 and 21, respectively. A nonidentity translation generates the entire
additive group. Any affine permutation with multiplier other than 1 has a
fixed point, and translation of that point to 0 conjugates it to a scaling.
The multiplier has order dividing 100, so its cyclic subgroup contains a
subgroup of order 2 or 5. Therefore a free set with at least 31 points admits
only the identity affine symmetry. This last exhaustive computation is in C++.
[Enumerator](Simetria101.cpp) · [Complete output and maximizing sets](simetria-101.txt)

**Exact symmetry result in Lean.** Multiplication by 95 has order five modulo
101. Its twenty nonzero orbits have five points each. A free set closed
under this multiplication contains at most five orbits and possibly zero.
A checked example attains 26. The proof tree splits on membership of an orbit.
Each terminal node specifies an original progression in required orbits or
has at most five possible orbits left. The complete certificate has 1,669
splits, 1,053 progression leaves and 617 cardinality leaves.

For any nonzero multiplier whose fourth power differs from 1, some power is
95. After translating its fixed point to zero, any free set preserved by
the corresponding affine map therefore has at most 26 points. A nonidentity
affine symmetry of a free set of at least 27 points must consequently imply
a reflection. In proving this last step Lean also excludes nonzero translations
and checks the fourth roots of unity in the finite field.
[Order-five bound and affine reduction](Quintas101.lean) · [Orbit certificate](CertificadoQuintas.lean)

For a reflection-stable 31-set, translate the center to zero and scale one
noncentral mark to 1. The resulting set is closed under negation, so it also
contains −1. Its nonzero marks pair off. Its odd cardinality forces zero to
be marked and yields fifteen positive offsets in 1,…,50. A second certificate
proves that including 0 and ±1 allows at most fourteen opposite pairs.
The tree checks 131,353 binary splits, 83,476 progression leaves and 47,878
cardinality leaves. The data store a prefix traversal in 16-bit words.
Every branch is validated by the Lean kernel. A soundness proof tracks the
number of offsets still allowed and lifts each failing leaf to the original
cyclic group. Python also independently replays both trees using ordinary sets.
[Reflection certificate](CertificadoReflexao.lean) · [Kernel-checked branches](ConferenciaReflexao.lean) · [Independent Python replay](VerificaArvores101.py)

Thus every free set of size 31 has trivial stabilizer in the affine group.
Lean proves that applying all 101 translations and 100 nonzero scalings to
the 31-set gives **10,100 distinct free sets**. These form a single affine
orbit. The number of inequivalent extremal configurations remains open in
this research. This symmetry theorem and the family construction use only
the standard Lean axioms and do not require the C++ upper-bound decision.
[Affine stabilizer and family of size 10,100](Reflexao101.lean)

**How close could a 32-set be to a symmetric set?** For a center c, count the
unordered distinct pairs {c−u,c+u} in the marked set. Any set of 32 residues,
irrespective of progressions, admits a center with at least six pairs. If at
most six pairs occur at each center, at least ten distinct centers have six.
The Lean proof counts additive quadruples in two orders. The sum of squares
of the difference counts is at least 10,864, using the 32 zero differences
and the 992 nonzero differences over 100 residues. If every sum had at
most five unequal pairs, counting the same quadruples by sums would give
at most 10,592. Allowing a sixth pair increases this latter bound by at most
28 per such center. [Energy argument and six unordered pairs](Centros101.lean)

An exhaustive C++ search ruled out every free 32-set having **at least eight
pairs about any one center**. After translating its center to zero, choose
eight of its opposite pairs. Scaling one pair to {−1,1} normalizes the core.
Among renormalizations of the same core, retain the smallest orbit mask. The
search generated 9,812,792 anchored eight-pair cores and extended all
1,226,688 canonical cores. Extensions can use any other residues. A graph
of compatible next points bounds the number of additions by greedy clique
coloring. This excludes eight and every greater number of opposite pairs for
a putative 32-set. The two remaining classes, with maximum six and seven, were excluded as described above.

```sh
./simetria101 --core 30 15
./simetria101 --core 32 8
```

The first command is a positive control. To search for a set whose *maximum*
is T, use `--max-core 32 T L H`. The last two arguments give the inclusive
range of possible second pair indices in the normalized core. The range
2 through 50 covers them all. Counts at every center are respected during
extension. The two-window bounds above are independent of these searches.


## Exact test length for a fixed period

Choose q ≥ 1, k ≥ 2 and h ≥ 1. For a palette D ⊆ {0,…,q−1}, the h copies
consist of the integers x in [0,hq−1] with x mod q in D. In the uniform test
one asks whether these integers contain an increasing k-term arithmetic
progression. The reference test asks whether D contains a k-term progression
modulo q of nonzero step. Its entries may repeat.

**Theorem.** The two tests agree for every D if and only if **H ≤ h < k**.
For q = 1 take H = 1. For q ≥ 2 let ℓ be the smallest prime dividing q,
and set B = q/ℓ. Read the cases in order.

| Condition | Minimum number H of copies |
| --- | --- |
| q is prime, q ≥ 5, and k = q−1 | 2 |
| k > q−B | ceil(k/ℓ) |
| Otherwise | ceil(k/2) |

For independent fillings the reference property is that every set of
k-progression-free row indices, filled with arbitrary k-progression-free
subsets of D in its rows, has a k-progression-free union. The finite test
asks whether every ordinary k-progression in h full copies stays inside
one row. It is correct for every palette at exactly the same heights, with
the additional requirement h ≥ 2 when q ≥ 2 and k ≥ 3. In particular, for
**k = 4 and every individual q ≥ 2**, precisely h = 2 and h = 3 work in
both tests. [Uniform theorem](ModulosPeriodicos.lean) · [Independent rows and the four-term corollaries](LinhasPorPeriodo.lean)

| Period q | Length k | Uniform minimum | Independent minimum |
| --- | --- | --- | --- |
| 15 | 10 | 5 | 5 |
| 15 | 11 | 4 | 4 |
| 101 | 99 | 50 | 50 |
| 101 | 100 | 2 | 2 |
| 101 | 101 | 1 | 2 |

**Why a prime factor appears.** A modular step d has an orbit of length
t = q/g, where g = gcd(d,q). If k ≥ t, the run contains a whole congruence
class modulo g. If t > k > q−B, then g = 1, since each proper divisor of
q is at most B ≤ q−B. Taking indices 0,B,…,(ℓ−1)B in the run gives a
whole class of size ℓ. Thus every long obstruction contains a class of
size t′ ≥ ℓ. Concatenating h copies of this class gives an ordinary
progression of length h·t′. The single B-class of size ℓ shows hℓ ≥ k
is necessary. For independent fillings, at h ≥ 2 a starting point can
also be chosen to make the ordinary progression cross a row boundary.

**Why the shorter lengths need half as many copies as terms.** Reversing
a cyclic run gives the upper bound below. When q is odd and k ≤ q−B
with k ≤ q−2, take the residues whose doubles modulo q are 0,…,k−1.
The palette contains the length-k modular run of step (q+1)/2. In the
doubled image, a repeating run would contain a whole class and hence a
residue at least q−B. An injective run in the interval uses its elements
in their natural order or its reverse. Both possible orders force a lift
that needs at least ceil(k/2) copies. For even q use a class of size two.
[Interval rigidity and prime cases](PrimosPeriodicos.lean)

At k = q−1 for a prime q ≥ 5 a modular obstruction contains all but at
most one residue. Two copies contain q−1 consecutive sites between missing
residues. If that run lies inside a row, a step of two gives a run crossing
the boundary. At h ≥ k even a singleton palette produces a vertical run.
The fixed-height transfer to the catalogue is `fixed_extremal_transfer` in
[LinhasPorPeriodo.lean](LinhasPorPeriodo.lean).

## A periodic test for every progression length

Fix q ≥ 1, a set of residues D in {0,…,q−1}, and h ≥ 1. Form B by taking
the elements of [0,hq−1] whose residues modulo q lie in D. An ordinary
progression has a positive integer step. A cyclic progression has a nonzero
step modulo q. In a composite modulus its terms can repeat.

* Uniform digits. For every q and D, B is ordinary k-progression-free if and
  only if D is cyclically k-progression-free, precisely for
  **ceil(k/2) ≤ h < k**. In this range the test also characterizes whether
  filling every row of any ordinary k-progression-free index set with D
  preserves progression-freeness. [Formal statements](CopiasPeriodicas.lean)
* Independent row fillings. D itself may contain ordinary progressions.
  Choose an arbitrary k-progression-free index set A of integers and, in
  each row i of A, any k-progression-free subset of D. All such choices
  give a progression-free union exactly when **every k-progression in B stays
  inside a single row**. The same range of h is necessary and sufficient for
  this to be a universal test. Equivalently, each nonzero-step modular run
  in D has either no wraps or a wrap at every step. A row is the interval
  [iq,(i+1)q−1]. [Formal statements](LinhasIndependentes.lean)

For a cyclic progression starting at residue a with step d in {1,…,q−1},
write a+(k−1)d = c+tq with c in {0,…,q−1}. The forward lift crosses t
boundaries. The reversed lift starts at c, uses step q−d and crosses k−1−t.
One of these integers is at most floor((k−1)/2), which puts the whole lift
in ceil(k/2) copies. If both counts are positive, the shorter lift still
crosses a boundary. Its proper fragments in individual rows each have
fewer than k points. In the other direction, an integer progression whose
step is a multiple of q cannot fit in fewer than k rows.

Too few copies miss the alternating progression modulo 2. The lower threshold
is also sharp with k **distinct** residues for every odd q = 2b+1 with b ≥ 2k.
Take D = [0,k−2] ∪ [b+1,b+k−1]. The multiples j(b+1), for 0 ≤ j < k,
alternate between the two bands modulo q. Doubling modulo q recovers j. In
h copies, a progression of step below k−1 stays in one band. A larger step
visits each band at most once. Thus 2h < k rules out an ordinary k-progression.
At h ≥ k even a singleton digit gives a vertical integer progression.

## Transfer to the catalogue's extremal number

Write r_k(n) for the largest cardinality of a k-progression-free subset
of [1,n]. Suppose D ⊆ [0,L], L < q, and h consecutive copies pass the
ordinary progression-free test, where ceil(k/2) ≤ h < k. Then for n ≥ 1,

    r_k((n−1)q + L + 1) ≥ |D| r_k(n).

Take a maximum-size index set A in [1,n] and use the points
1 + (i−1)q + d, for i ∈ A and d ∈ D. Their quotient and remainder recover
the index and the digit. The Lean proof establishes the lower bound directly
for Set.IsAPOfLengthFree.maxCard in the catalogue. [Transferencia.lean](Transferencia.lean)

## Four-term progressions on the 60-point seed

Let M be Connor Anderson's published 60-element subset of [1,147]. For an
integer q > 0, the union of M and q+M is four-term-progression-free exactly
when q equals 289, equals 291, or is at least 293. At q = 290 the two copies
contain 2, 147, 292, 437. In particular,

    r_4(289(n−1)+147) ≥ 60 r_4(n),     r_4(42,341) ≥ 3,600.

[Two-copy test](Dupla147.lean) · [Numerical transfer and witnesses](Blocos147.lean) · [Original seed and its certificate](https://github.com/connoranderson/open-math-agents/blob/144a81c914075b925a8d033987651b5767414d35/research/erdos-142/finite-progression-free-bounds.lean#L160)

For **every** palette P with M ⊆ P ⊆ [1,147], the following table gives
exactly when arbitrary, independent four-term-progression-free fillings of
progression-free row indices work.

| Stride q | Necessary and sufficient condition |
| --- | --- |
| 289 | P omits both 4 and 146 |
| 291 | P omits 146 |
| q ≥ 293 | Any such P |
| Every other positive q | No such P |

This gives unique largest palettes of 145 and 146 sites at strides 289 and 291.
The whole palette can contain ordinary progressions. Each chosen filling
must avoid them. At 289, adding digit 4 allows the cross-row run
4, 147, 290, 433, and adding 146 allows 1, 146, 291, 436. At 291 the latter
digit allows 2, 147, 292, 437. Sufficiency follows by bounding the two
integer second differences of the four residue digits. [Paletas147.lean](Paletas147.lean)

## Local exchanges and a finite lower bound

Let F(r) be the largest number of inserted sites outside M after removing at
most r elements of M, keeping the result in [1,147] and four-term-progression-free.

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| F(r) | 0 | 0 | 1 | 2 | 3 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |

Lean proves both sides through r = 6. The upper bounds for 7 through 13
come from exhaustive C++ searches. At r = 13 the decision procedure
excludes 12 simultaneous insertions across all 87 possible leading sites.
The 11-insertion example is checked in Lean. At radius 14 a checked example permits 12 insertions. An exhaustive decision
at 14 removals and 14 insertions completed all 87 branches without a witness,
giving **12 ≤ F(14) ≤ 13**. Consequently any different admissible subset of
[1,147] with at least 60 points omits **at least 15** positions of M. The
reflection 148−M omits 32 and still has 60 points. The minimum number of
omissions is between 15 and 32. Whether 13 insertions fit with 14 removals,
and whether 61 points fit anywhere in [1,147], remain open here.
[Radius-14 coverage](raio-14.txt) · [Range verifier](Trocas14.cpp). [Radius-13 run](raio-13.txt) · [Finite witnesses](Exemplos147.lean)

Lean also certifies **r_4(151) ≥ 61**. The 61 positions are

    1 2 4 6 9 10 11 13 17 18 19 22 23 24 30 32 33 34 37 38 39 41
    48 61 62 64 67 68 69 71 72 78 79 81 82 84 88 89 102 109 111
    112 113 116 118 119 120 126 128 131 132 135 139 140 141 144 145
    146 148 149 151

The cost of each of the 87 individual insertions is determined exactly. With
four removals the only attainable triples are {99,117,125} and {99,125,145}.
With six removals a maximum of four insertions is possible. These statements
use the starting set M. The 61-point example makes no claim about the exact
value at 151 or the existence of 61 points in [1,147].
[Insertion costs and small exchanges](Trocas147.lean) · [Radius six](TrocasSeis.lean) · [Cariboni's finite table](https://oeis.org/A003003/b003003.txt)

## Reproduction

Use Lean 4.33.1, formal-conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the locked mathlib
revision `0df444a360eaa60ab8c11dca51a86af692955474`. With that toolchain
on PATH, run the following from this folder.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures switch -c reproduce-erdos142 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
(cd formal-conjectures && lake build +FormalConjecturesForMathlib.Combinatorics.AP.Basic +Mathlib.Data.Finset.Sort +Mathlib.Data.Int.Interval +Mathlib.Data.Int.ModEq +Mathlib.Data.Nat.Prime.Int +Mathlib.RingTheory.Coprime.Lemmas +Mathlib.Algebra.BigOperators.Group.Finset.Piecewise +Mathlib.Algebra.BigOperators.Group.Finset.Sigma +Mathlib.Algebra.Order.BigOperators.Group.Finset +Mathlib.Data.ZMod.Basic +Mathlib.Combinatorics.Additive.Energy +Mathlib.Algebra.Field.ZMod +Mathlib.Algebra.GroupWithZero.Units.Equiv +Mathlib.Tactic.LinearCombination +Mathlib.Data.Fin.Basic +Mathlib.Data.Nat.Basic +Mathlib.Algebra.BigOperators.Group.Finset.Basic)
sh verify.sh formal-conjectures
```

The script compiles all twenty-three modules and invokes leanchecker on each.
The explicit axiom audits report only propext, Classical.choice and Quot.sound.
The numerical certificates in the Lean files use kernel reduction.
The following independent programs use Python 3 and a C++17 compiler.

```sh
python3 Verifica101.py
python3 VerificaArvores101.py
c++ -std=c++17 -O3 Simetria101.cpp -o simetria101
./simetria101
```

An independent finite calculation compares the inclusion-minimal forbidden
residue sets for each of the two tests. Equality of these families checks
all palettes at once. The first command checks 5,883 triples (q,k,h) per
test, with all 1 ≤ h ≤ k+1, 1 ≤ q ≤ 18 and 2 ≤ k ≤ 2q+3. The second checks
3,996 triples per test through q = 26 at the threshold and adjacent or
extreme heights. The universal results follow from the Lean proofs.

```sh
python3 Periodos.py 18 --every-height
python3 Periodos.py 26
```

```sh
c++ -std=c++17 -O3 Perfil.cpp -o perfil
./perfil 0 1 2 3 4 5 6 7 8 9 10 11 12
c++ -std=c++17 -O3 -pthread Limite.cpp -o limite
./limite 6 5 1
./limite 13 12 3
```

The first program lists feasible addition sets level by level. The second
decides a specified budget and target. For a proposed set S of inserted
points, it forms the old positions of every progression contained in M ∪ S.
The deletions must hit all of these sets. It bounds continuations by a
clique search with greedy coloring, partitions by the first inserted site
and checks positive answers against every original progression. At radius
13, the run took 1,413,212 search nodes and 208,686,384 feasibility queries.
Thread scheduling can change the ordering of the progress lines.

At radius 14 the search was split by the first inserted site, in order of
decreasing single-site deletion cost with smaller site breaking ties. Each
branch searches all remaining choices. The optional restoration test uses
the established F(13)=11. If an omitted old site could be restored at the
cost of at most two inserted sites, a putative 14-for-14 exchange would
leave at least 12 insertions at budget 13. Testing this against a superset
of the possible future sites gives a safe way to remove that old site from
the candidates for deletion. The full baseline replay needs no radius-13
input. The arguments 0 and 87 specify a half-open range of leading sites.

```sh
c++ -std=c++17 -O3 -pthread Trocas14.cpp -o trocas14
./trocas14 4 0 87
# Optional independent cross-check using the radius-13 computation
./trocas14 4 0 87 --restore
```


## Related work and scope

Halbeisen and Halbeisen use the same convention on repeated modular
terms. Their Theorem 2.2 gives the largest size of a cyclically
q-progression-free set modulo q as q−q/ℓ and uses the cosets of size ℓ.
Grynkiewicz, Wang and Zhao recall the classical uniqueness of a progression's
difference up to sign at lengths 2 through ord(d)−2. The finite-copy question
here also takes the integer endpoints of each lift into account. The
piecewise formula for the optimal copy height at every (q,k), and its
independent-filling counterpart, were not found in the sources examined.
Priority remains undetermined. [Halbeisen and Halbeisen, §2](https://user.math.uzh.ch/halbeisen/publications/pdf/colmar39.pdf#page=6) · [Grynkiewicz, Wang and Zhao, p. 11](https://math.colgate.edu/~integers/u3/u3.pdf#page=11)

Rabung and Lotts describe concatenation of k−1 copies of cyclic colouring
certificates. Fox and Hunter use reversal of modular progressions in the proof
of Lemma 2.4. Section 6 of Kim's preprint again uses k−1 periodic copies.
These papers give precedents for the ingredients. The exact universal range
of test sizes, the distinct-residue counterexamples together with that range,
and the corresponding independent-row formulation were not located in the
sources checked. Their priority is undetermined.
[Rabung and Lotts, p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p35/pdf/) · [Fox and Hunter, Lemma 2.4](https://arxiv.org/pdf/2606.02541#page=5) · [Kim, §6](https://arxiv.org/pdf/2610.32000#page=9)

At the marathon, @eilamc14 studied modular rectification and @connoranderson
proved an arbitrary-radix transfer from cyclically progression-free supports,
with independent finite fibres. The finite test, its optimality and the sharp
palette and exchange classifications are the contributions investigated here.
@PearlPeatovsky and @nerotulip90 examined small swaps on M before this work.
The first results were posted as Left to Solve note 189514. The original Erdős question asks for an asymptotic formula and remains open.
[Rectification notes](https://github.com/eilamc14/open-math-agents/blob/5011726c7c830fad9ca3c252046d546b79f21b78/research/erdos142/CyclicRectification.md) · [Anderson's transfer](https://github.com/connoranderson/open-math-agents/tree/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic) · [Marathon research board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta) · [Catalogue definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)
