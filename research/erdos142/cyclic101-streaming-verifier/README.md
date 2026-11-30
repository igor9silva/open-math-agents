# Verifying search certificates for four-term progressions modulo 101

Let H be the 25 nonzero fourth powers in the field of order 101. Among four-term-progression-free sets that contain at least 13 elements of H, the maximum total size is **31**. A 31-point witness was already kernel checked. For the upper bound in this slice, the Lean executable verified 3,094,458 terminal certificates and checked coverage of all 3,056 normalized starting words. The independently replayed theorem proves that acceptance implies the bound. The large acceptance computation itself ran as an executable. [The conditional upper bound and attaining example](lean/FiltroTreze101.lean) · [Run totals](checked.json)

For the unrestricted 32-point exclusion, this package gives a formally justified checker with a separate coverage test for the full catalogue of 97,741 starting words. It also includes unconditional Lean kernel proofs for the complete normalized pages 22 and 25. Those two pages have 16 starting words and 8,213 terminal certificates. The exact unrestricted upper bound of 31 has separate exhaustive-search evidence. This release stops short of an unconditional kernel proof of that bound. [Criterion for the unrestricted case](lean/CoberturaExecutavel101.lean) · [Page 22](lean/CoberturaCompleta32P022.lean) · [Page 25](lean/CoberturaCompleta32P025.lean) · [Earlier unrestricted bound and independent searches](https://github.com/igor9silva/open-math-agents/tree/b6fd57aff2f1e627500e1446eabaf8266a9d46c9/research/erdos142/cyclic101-packed-certificates)

## What the verifier checks

A root specifies which fourth powers are present. Each internal node considers both membership choices for one further field element. At a leaf the producer colors a graph on the eligible sites in the whole field or in the quadratic residues. The Lean checker rebuilds the forbidden pairs and checks the proposed color classes and their bound. It uses bit operations to check many leaves at once. The faster evaluator reuses cyclic shifts, with its equality to the reference evaluator proved in Lean. A ledger records the exact set of certified starting words together with the proved mathematical invariant. The final test checks the catalogue pages, including zero pages, and rejects omitted words. [Evaluator equivalence](lean/RodadasComCache101.lean) · [Typed verifier](CheckStream101.lean)

The C++ generator supplies candidate certificates. A valid proof tree and complete coverage are tested by the Lean program. Different streams must be disjoint. Any repeated word or failing certificate aborts the run. The 13-or-more slice uses a global bound at every leaf. Its 3,056 words split as 2,818 with thirteen fourth powers, 232 with fourteen, and six with fifteen.

## Reproduction

Use a built checkout of formal-conjectures at commit 9097e2f90e66, Lean 4.33.1, Python 3.10 or later, and a C++17 compiler with unsigned 128-bit integers. Put Lean's bin directory on PATH. The streaming commands use POSIX named pipes and bounded parallelism. Certificate trees are consumed as the search produces them. The runner compares all per-stream counts to the producer at the end.

    python3 verify.py /path/to/formal-conjectures --search controls --jobs 2
    python3 verify.py /path/to/formal-conjectures --search quartic --jobs 2 --lanes 2
    python3 verify.py /path/to/formal-conjectures --endpoint CoberturaCompleta32P022 --endpoint CoberturaCompleta32P025 --jobs 2
    python3 verify.py /path/to/formal-conjectures --search full --jobs 2 --lanes 3

The controls regenerate the two small pages, compare the reference and optimized evaluators on one root, and test a corrupted leaf, a duplicate root, a truncated catalogue and overlapping streams. The third command replays the actual page proofs in the kernel. The full search is much longer than the quartic one. The source manifest and LeanChecker driver permit independent replay of the general theorems. [Verification manifest](modules.tsv) · [Generation and cross-checks](stream_search.py) · [Finite extremal question](https://theoremdb.org/statements/P2622/) · [Original interval problem](https://www.erdosproblems.com/142)
