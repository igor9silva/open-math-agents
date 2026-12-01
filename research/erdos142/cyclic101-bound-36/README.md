# A 36-point upper bound for four-term-progression-free subsets of the 101-cycle

Every subset of ℤ/101ℤ containing no four-term arithmetic progression of nonzero step has at most **36 points**. The ordinary Lean 4.33.1 kernel checks this bound unconditionally. The previous kernel bound in the archive was 37. A separate exhaustive computational classification gives the exact maximum 31 and its 16 affine classes. [Global theorem](lean/Upper36Complete.lean) · [Axiom report](receipts/global.txt) · [Previous bound](../cyclic101-bound-37) · [Exact computational classification](../cyclic101-final-certificates)

A putative larger set contains a free subset of size 37. An affine change of coordinates puts at least 21 points in the nonzero squares and at least 11 among the nonzero fourth powers. A rotation chooses the least 25-bit word indicating the occupied fourth powers. These words split into 22 nonempty pages. For each of the 49,834 admissible starting words a binary tree branches on inclusion of another point. Each leaf checks a coloring that bounds the cardinality of the entire set by 36 or its intersection with the squares by 20. Both conclusions contradict the normalized counterexample. [Reduction](lean/Reduce37.lean) · [Group verifier](lean/CompactForests.lean)

| Quantity | Count |
| --- | ---: |
| Starting words | 49,834 |
| Pages | 22 |
| Groups of trees | 673 |
| Square-bound leaves | 1,398,914 |
| Whole-set-bound leaves | 2,203,742 |
| All leaves | 3,602,656 |
| Largest single tree, in leaves | 654 |

A clean regeneration from the public C++ producer matched each page digest and all 855 Lean source digests. The 699 modules for this bound compiled and replayed against 156 previously replayed dependencies. All 855 replay markers and the final axiom report are recorded. An additional fresh run rebuilt the entire 27-module dependency closure for the 104-leaf sample. Replacing the whole-field candidate mask with zero made that test fail in the kernel. [Source digests](modules.tsv) · [Replay records](receipts/modules.tsv) · [Independent regeneration](receipts/regeneration.txt) · [Fresh sample](receipts/clean-sample.txt) · [Rejected control](receipts/rejected-sample.txt)

## Independent C++ check

A second reader reconstructs the admissible starting words, all tree branches and the four-term progressions certifying each exclusion. It verified all 3,602,656 leaves for 36 and all 5,302,770 leaves for 35. With the original size-31 normalization, it also verified all 5,777,029 leaves on classification pages 14 and 18, including the fourteen surviving placements. Supplying only page 22 as a proposed global certificate made the reader reject the missing starting words. [Reader and checked parameters](audit.py) · [Bound 36](receipts/independent-upper36.txt) · [Bound 35](next-bound/receipts/independent-upper35.txt) · [Two classification pages](receipts/independent-rosters.txt) · [Rejected control](receipts/incomplete-forest.txt)

Run the reader in each prepared directory. The last line uses the sources of the [two-page catalogue](../cyclic101-two-quartic-rosters).

    python3 audit.py upper36 /path/to/36-work
    python3 audit.py upper35 /path/to/35-work
    python3 ../cyclic101-two-quartic-rosters/prepare.py /path/to/roster-work
    python3 audit.py rosters /path/to/roster-work

The files of the compact source kit were assembled in an isolated directory and used to regenerate all three forests and run the independent reader. [Compact-source verification](receipts/compact-kit.txt)

## Reproduction

Use an already built checkout of Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Lean 4.33.1 on your path. Keep the sibling directories for the final certificates, packed certificates, 37-point bound and split classification in the same research checkout. You will need Python 3.10 or later, a C++17 compiler supporting unsigned 128-bit integers, and several gigabytes of writable space. The second command replays the full closure in a fresh directory. A single worker keeps the memory demand manageable. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

    python3 prepare.py /path/to/36-work
    python3 ../cyclic101-bound-37/verify.py /path/to/formal-conjectures /path/to/36-work --manifest modules.tsv --target Upper36Complete --jobs 1

For the small complete example, pass `--target Cap36P22G000` to the verifier. The follow-up directory contains a separately generated candidate proof for 35, its first checked page and its exact replay boundary. [Follow-up at 35](next-bound)
