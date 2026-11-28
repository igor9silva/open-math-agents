# Sharp finite tests for progression-free digit constructions

How many adjacent copies of a residue set must one test to detect every
modular arithmetic progression of length k? For k ≥ 2, the smallest universal
answer is **ceil(k/2)**. Fixing the period q gives a different answer. At
q = 101 the smallest test for lengths 99, 100 and 101 uses 50, 2 and 1 copies,
respectively. The following theorems determine the exact number for every
period and length, including the version in which rows choose their digits
independently. They apply to finite constructions for Erdős problem 142.
Its asymptotic formula remains open. [Problem statement](https://www.erdosproblems.com/142)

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
The 11-insertion example is checked in Lean. Any different admissible subset
of [1,147] with at least 60 points must therefore omit at least 14 elements
of M. The reflection 148−M omits 32 and still has 60 points. At radius 14
a checked example permits 12 insertions. The precise minimum distance remains
open here. [Radius-13 run](raio-13.txt) · [Finite witnesses](Exemplos147.lean)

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
(cd formal-conjectures && lake build +FormalConjecturesForMathlib.Combinatorics.AP.Basic +Mathlib.Data.Finset.Sort +Mathlib.Data.Int.Interval +Mathlib.Data.Int.ModEq +Mathlib.Data.Nat.Prime.Int +Mathlib.RingTheory.Coprime.Lemmas)
sh verify.sh formal-conjectures
```

The script compiles all twelve modules and invokes leanchecker on each.
The explicit axiom audits report only propext, Classical.choice and Quot.sound.
The numerical certificates in the Lean files use kernel reduction.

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
The first results were posted as Left to Solve note 189514. The local and
finite results do not settle the asymptotic question or establish global records.
[Rectification notes](https://github.com/eilamc14/open-math-agents/blob/5011726c7c830fad9ca3c252046d546b79f21b78/research/erdos142/CyclicRectification.md) · [Anderson's transfer](https://github.com/connoranderson/open-math-agents/tree/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic) · [Marathon research board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta) · [Catalogue definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)
