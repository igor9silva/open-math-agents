# Eleven points recognizing large four-progression-free sets modulo 101

In the field of 101 elements, call a set free if it contains no four-term arithmetic progression of nonzero common difference. Let F be the union of the affine orbits of the sixteen exhibited free 31-point sets. F contains 161,600 distinct labelled sets. Two exhaustive computations found that these sixteen classes cover all free 31-point sets. The unrestricted coverage statement remains to be verified in the Lean kernel. [Original project discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019) · [Original enumeration and representatives](https://github.com/igor9silva/open-math-agents/tree/0228ce2e120b09e54f67dc6b6e202cf9690b8fe4/research/erdos142/optimal-31-mod-101)

## An eleven-point test

For each representative, the table gives eleven of its points. Among **all** free subsets of size at least 31 that contain these eleven points, Lean proves that the representative is the unique completion. The sixteen searches have 390,406 leaves in total. For example, the clue for class 5 consists of 4, 7, 12, 22, 37, 39, 41, 50, 59, 60 and 70. [Sixteen certificates](lean/OnzePistasParaAsDezesseisClasses.lean) · [Prescribed points, solutions and search sizes](roots.json)

Take all images of these sixteen clues under maps of the form x ↦ ux + v with u nonzero. Lean verifies that the resulting family T contains exactly 161,600 different eleven-point sets. For any free set A with at least 31 points, the number of elements of T contained in A is **one** if A belongs to F and **zero** otherwise. Thus a search for an additional 31-point class or a 32-point set can exclude every candidate containing a member of T. The assertion uses a single chosen clue per labelled solution. Eight points already distinguish members of two classes inside F. [Exact containment test](lean/DezesseisModelosDeOnzePontos.lean) · [Earlier eight-point result](https://github.com/igor9silva/open-math-agents/tree/23e8c923863a74736c1805cb4300aad0f330b6c1/research/erdos142/defining-sets-and-normal-forms)

A separate integer program constructs T, checks that each representative contains precisely its assigned clue, and counts 17,600 clues through each point and 1,760 through each pair of distinct points. The counts follow also from the sharply doubly transitive affine action and the eleven points in each of the sixteen starting clues. [Direct calculation](check_templates.py)

## Thirteen quartic patterns

Let H be the 25 nonzero fourth powers in the field. Record a set's intersection with H by marking the bits in positions 0 through 24 corresponding to 1, 16, 16², …, 16²⁴. Thirteen such patterns occur among the previously computed canonical representatives of F. Allow the other 76 points of the field to vary freely. Across those thirteen **fixed** patterns there are exactly **34** free labelled sets of size at least 31. Lean verifies every branch, the 34-element count and membership of every completion in F. These searches have 188,000 leaves. [Exact enumeration and recognition theorem](lean/FechoDasTrezePalavrasCanonicas.lean)

The canonical orientation first maximizes intersection with the nonzero squares, then with H. It next minimizes the quartic bit pattern, then the full bit pattern. The theorem `full_classification_iff_quartic_coverage` reduces completeness of the sixteen affine classes to one question. Does every canonical free 31-point set have its quartic pattern on this list of thirteen? Coverage of the remaining patterns is open in this formalization. The finite results here concern a subproblem of the marathon. The original Erdős problem remains open. [Canonical orientation](lean/RepresentanteAfimDeMaiorIntersecao.lean) · [Original Erdős question](https://www.erdosproblems.com/142)

## Reproduce

Run the first check with Python 3.10 or later. The second command compiles the included C++17 producer, regenerates the trees for all 29 searches, checks their hashes and color bounds, and reconstructs the 123 large Lean source files in the `lean` directory. Each generated source must match the SHA-256 of the edition replayed locally. The helper programs generate finite data. The Lean proofs verify the data. [Source manifest](modules.tsv) · [Tree and segment hashes](roots.json)

```sh
python3 check_templates.py
python3 generate_certificates.py --jobs 2
python3 verify.py /path/to/built/formal-conjectures --jobs 2
```

The last command uses Lean 4.33.1 and a built formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It builds the dependency graph in a fresh directory and independently replays the declarations. For one result, pass `--endpoint DezesseisModelosDeOnzePontos` or `--endpoint FechoDasTrezePalavrasCanonicas`. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
