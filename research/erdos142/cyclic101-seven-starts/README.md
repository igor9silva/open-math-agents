# Seven parallel triples in a 32-point subset of the 101-cycle

Let a *start* for a prescribed nonzero step s be a point x for which x, x+s and x+2s all belong to the set. This certificate excludes the coexistence of seven such starts and 32 points in a set with no four-term progression of nonzero step. The result also follows from the separately computed global maximum of 31. This search isolates the effect of seven parallel triples within the [finite profile](../parallel-triples-101).

A dilation first changes the step to one. The cyclic prefix lemma allows an origin for which every initial segment of length w contains at least ⌈7w/101⌉ starts, including a start at zero. From that root the search branches on triple starts. A leaf either colors the eligible starts in a prefix with too few colors to meet its quota, or colors the eligible points with fewer than 32 colors. An omitted candidate or a pair in the same color is excluded by an explicitly reconstructed four-term progression. [Kernel proof of the normalization](lean/SevenNormalization.lean) · [Soundness of the tree and its leaves](lean/SevenColoring.lean)

The C++ search produced 301,413 nodes and 150,707 negative leaves. A separate Python program walked the entire tree and reconstructed witnesses for the omitted candidates and conflicting pairs. All generated sources were hashed. The ordinary Lean kernel checked the normalization, the soundness argument and 128 of the 2,461 generated modules. The global certificate and the two final corollaries still require the remaining replay. [Search and regeneration](receipts/regeneration.txt) · [Kernel reports](receipts/normalization.txt) · [Fresh six-module replay](receipts/clean-normalization.txt) · [Completed generated modules](receipts/partial-replay.tsv) · [Conditional completion target](lean/SevenProfile.lean)

## Reproduction

From this directory, compile the search and generate all 2,468 pinned sources in a new directory. Use Python 3.10 or later and a C++17 compiler supporting unsigned 128-bit integers. Run the existing verifier against a built copy of Formal Conjectures at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Lean 4.33.1 on the path. For a small proof, the second command replays the normalization. To attempt the full outstanding replay, select `--target SevenProfile`. [Pinned source manifest](modules.tsv) · [Verifier](../cyclic101-bound-37/verify.py)

    python3 prepare.py /path/to/seven-work
    python3 ../cyclic101-bound-37/verify.py /path/to/formal-conjectures /path/to/seven-work --manifest modules.tsv --target SevenNormalization --jobs 1
