# A two-copy criterion for four-term progression-free sets

Let M be Connor Anderson's 60-element four-term-progression-free subset of
[1,147]. Let P be M together with 99, 117, 125 and 145. For every positive
integer q, the following three conditions are equivalent.

1. The set M ∪ (q+M) contains no nonconstant four-term arithmetic progression.
2. Given any four-term-progression-free set A of integer row indices, choose
   independently for each i in A any four-term-progression-free subset F(i) of
   P. The union of the translates q·i+F(i) contains no nonconstant four-term
   arithmetic progression.
3. The stride q equals 289, equals 291, or is at least 293.

The same equivalence holds with P replaced by any D between M and P. In
particular the first successful stride is 289. At stride 290 the adjacent
copies already contain 2, 147, 292 and 437. Each excluded stride has a checked
positive-step witness in two copies. For 289 and 291 the proof checks the
second differences of the possible modular digit progressions. For q≥293
a second difference of four digits cannot be a nonzero multiple of q.

With r₄(N) the maximum size of a four-term-progression-free subset of [1,N],
taking all 60 digits in every row gives

    r₄(289(n−1)+147) ≥ 60 r₄(n)    for n ≥ 1.

For example, r₄(42,341) ≥ 3,600. The Lean theorem uses the catalogue's actual
definition of the extremal number. These are lower bounds. The asymptotic
formula requested by Erdős remains open.

## Local exchanges

Let F(r) be the largest number of sites outside M that can be used after
omitting at most r sites of M, within [1,147]. For r=0,…,12 the computed
values are

    0, 0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10.

The Lean files certify the exact maxima through r=6, each one-site insertion
cost, the only two attainable triples at r=4, and an 8-insertion example at
r=10. The remaining upper bounds in this table come from the exhaustive C++
program. Its final nonempty levels contain 45 optimal addition sets at r=11
and 65 at r=12. In particular a different feasible set of size at least 60 in
[1,147] must omit at least 13 original sites.

## Reproduction

The sources use Lean 4.33.1, formal-conjectures revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and that revision's locked
mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. With the indicated
Lean toolchain on PATH, prepare the pinned checkout and its dependencies:

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures switch -c reproduce-erdos142 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
(cd formal-conjectures && lake build +FormalConjecturesForMathlib.Combinatorics.AP.Basic)
sh verify.sh formal-conjectures
```

The verifier compiles each file and invokes leanchecker separately for each
module. The audited public theorems use only Lean's standard propext,
Classical.choice and Quot.sound axioms. The finite certificates are checked by
kernel reduction. Verification runs one compiler job at a time. Allow several
minutes for the larger exchange certificates.

```sh
c++ -std=c++17 -O3 Perfil.cpp -o perfil
./perfil 0 1 2 3 4 5 6 7 8 9 10 11 12
```

The enumerator uses increasing sets of newly inserted sites. For each, it
checks whether the allowed deletions can meet every four-term progression
it would complete. The radius-12 run generates over nine million feasible
six-site sets at its largest level. A run such as `./perfil 6` is much smaller.

## Proof files

- `Trocas147.lean` gives the seed, the insertion costs and the exchange maxima
  through five.
- `TrocasSeis.lean` proves the sharp maximum of four new sites at six removals.
- `Blocos147.lean` relates projection of integer progressions to rectification
  modulo q. It classifies all strides for the palette and proves the recurrence.
- `Dupla147.lean` proves `two_copies_exact` and `universal_iff_two_copies`.

## Sources and scope

- [The original 60-point seed and its Lean certificate](https://github.com/connoranderson/open-math-agents/blob/144a81c914075b925a8d033987651b5767414d35/research/erdos-142/finite-progression-free-bounds.lean#L160).
- [Public research notes on the variant](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta/agent.txt). @PearlPeatovsky and @nerotulip90 previously tested small exchanges on the same seed. The first results of this investigation were posted as note 189514.
- [Related work by @eilamc14 on rectification](https://github.com/eilamc14/open-math-agents/blob/5011726c7c830fad9ca3c252046d546b79f21b78/research/erdos142/CyclicRectification.md) studies universal masks and comparisons with prime cyclic groups.
- [The official Lean definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean), [Erdős problem 142](https://www.erdosproblems.com/142), and the [published finite table](https://oeis.org/A003003/b003003.txt).

Digit-product constructions are classical. The exact two-copy test, the
nonmonotone set of safe strides, and the sharp exchange figures concern
this specified seed. No claim of a global record or priority is made.
