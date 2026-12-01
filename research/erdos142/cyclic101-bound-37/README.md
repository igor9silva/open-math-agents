# A 37-point upper bound for four-term-progression-free sets modulo 101

The ordinary Lean 4.33.1 kernel proves that every subset of ℤ/101ℤ containing no four-term arithmetic progression of nonzero difference has at most **37 points**. This improves the previous ordinary-kernel upper bound of **39** in this archive. A separate exhaustive computation establishes the exact maximum **31** and its 16 affine classes. The ordinary-kernel proof of that exact global classification remains open. [New theorem](lean/TrintaESetePorBlocos.lean) · [Previous bound](../cyclic101-packed-certificates) · [Exact classification and audit](../cyclic101-final-certificates)

## Proof

A hypothetical set of size at least 38 has a free subset of size 38. An affine change of coordinates puts at least 22 of its points in the nonzero squares and at least 11 in the nonzero fourth powers. Multiplication by a fourth power lets us choose the least cyclic rotation of the 25-bit word recording which fourth powers occur. The exact starting-word test and a kernel-checked cover handle every word that can arise. [Affine reduction and population test](lean/FiltroOnze101.lean) · [Page cover and final deduction](lean/TrintaESetePorBlocos.lean)

For each starting word, a binary tree branches on inclusion of another residue. At each leaf a coloring proves one of two bounds. Either the whole set has at most 37 points, or its intersection with the squares has at most 21. The verifier derives color conflicts from actual four-term progressions and checks the present and absent sites along every path. Both alternatives contradict the normalized counterexample. [Checker for the two bounds](../cyclic101-packed-certificates/lean/FlorestaDeBlocos101.lean)

| Quantity | Count |
| --- | ---: |
| Starting words | 49,834 |
| Nonempty pages | 22 |
| Groups of trees | 520 |
| Leaves using the square bound | 689,849 |
| Leaves using the whole-set bound | 786,696 |
| Total leaves | 1,476,545 |
| Largest tree, in leaves | 290 |

## Reproduction

Check out this research branch with the sibling directories `cyclic101-final-certificates` and `cyclic101-packed-certificates`. Use Python 3.9 or later, a C++17 compiler supporting unsigned 128-bit integers, and an already built checkout of formal-conjectures at the linked revision with its pinned Lean toolchain. Run the following in this directory. The first command enumerates all canonical words, reconstructs the certificate forest and checks all 698 Lean source digests. The second compiles the full dependency closure into a fresh directory, replays each module with LeanChecker and checks the axioms of the final theorem. Objects and logs stay in the chosen output directory. [Pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source hashes](modules.tsv)

    python3 prepare.py /path/to/work
    python3 verify.py /path/to/formal-conjectures /path/to/work --jobs 1

To run a smaller end-to-end check after preparation, add `--target FlorestaM38G519` to the second command. Its closure contains 24 modules. Verification of the larger groups used a 13,500 MB memory limit per Lean compiler process. The reproduction driver defaults to 16,000 MB and one process at a time.

The regenerated forest had SHA-256 `a2a7fc11406fca77783b1fc0cfec04c70eb46a6caab92c05ec53ccee8e2d4f59`. We matched all source digests against the files used for verification and collected per-module replay confirmations, reusing earlier verified dependencies and tree groups. The 24-module example also passed from a fresh build. As a negative control, replacing its full-field candidate mask with zero made the kernel reject the certificate. The final theorem reports only `propext`, `Classical.choice` and `Quot.sound`. [Forest regeneration](receipts/forest.log) · [Kernel replay records](receipts/kernel.log) · [Fresh example](receipts/clean-sample.log) · [Rejected control](receipts/rejected-control.log)
