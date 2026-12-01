# Two complete pages of the 31-point classification modulo 101

The ordinary Lean kernel excludes every candidate on two nonempty pages of the global classification of four-term-progression-free sets in ℤ/101ℤ. Page 22 contains four starting words and page 25 contains twelve. For either page, a free set whose normalized fourth-power word occurs there and which contains at least 18 nonzero squares has at most 30 points. All 23,177 leaves have been formally checked, including 3,568 square bounds and 19,609 whole-set bounds. The two pages contain no 31-point solution. [Page exclusions](lean/PrimeirasPaginasDaClassificacao101.lean)

The earlier global search used 143,926 starting words. Its C++ audit established the exact maximum of 31 and the complete list of 16 affine classes. This package advances the independent ordinary-kernel proof of that classification. Lean proves that 106 of the 128 pages have an empty starting mask and that the two pages above are covered. A certificate covering the remaining twenty named pages now suffices for the classification. They contain **143,910 starting words** in the independent enumeration. Previous proofs for individual words can also be reused. [Remaining-page theorem](lean/RemainingClassificationPages101.lean) · [Global classification and audit](../cyclic101-final-certificates)

The construction also supplies a general conversion from ordinary exclusion certificates to the global classification register. It can reuse any branch proof that bounds either the whole set or its square intersection. The page labels are the quotients of the least 25-bit quartic word by 2¹⁸. They have meaning only after the affine and cyclic normalizations. [Conversion and page definitions](lean/PrimeirasPaginasDaClassificacao101.lean)

## Reproduction

Use the same pinned Lean 4.33.1 environment, Python 3.9 or later and C++17 compiler as the 37-point bound. Keep this directory alongside `cyclic101-bound-37`, `cyclic101-final-certificates`, `cyclic101-packed-certificates` and `cyclic101-streaming-verifier` in the research checkout. The first command enumerates the words, rebuilds every certificate and checks all source hashes. The second runs the ordinary Lean kernel and independently replays the 208 modules needed for the twenty-page theorem. [Toolchain and environment](../cyclic101-bound-37) · [Source hashes](modules.tsv)

    python3 prepare.py /path/to/pages-work
    python3 ../cyclic101-bound-37/verify.py /path/to/formal-conjectures /path/to/pages-work --manifest modules.tsv --target RemainingClassificationPages101 --jobs 1

The final theorem reports only `propext`, `Classical.choice` and `Quot.sound`. Its complete 208-module closure was also rebuilt from the reproduced sources and replayed in a clean directory. The two pages are a small part of the full search. The remaining twenty pages are a sufficient formal obligation and need substantially more work. [Reconstruction receipt](receipts/forest.log) · [Kernel replay of the new modules](receipts/new-modules.log) · [Clean rebuild](receipts/clean-classification.log)

## A test for pruning the remaining search

Suppose a branch requires the sites in P and permits only sites in U. Any completion with n points must put at least n − |U ∖ S| points in a template S, since only |U ∖ S| sites are available outside it. Combining that count with the points already required in S bounds the affine score of a completion. In a canonical placement no competing affine frame can have a larger score. Lean proves the resulting exclusion rule and checks a concrete branch where the competing frame needs a score of at least 500 while the reference frame permits at most 477. [General rule](lean/BoundsForAffineBranches101.lean) · [Concrete excluded branch](lean/AffineBranchWitness101.lean)

We tested three specified weight-nine words, selected at the 10th, 50th and 90th percentiles of the ordered words without a known 31-point completion. Their original trees had 103,834 leaves. With the same upper bound in the reference frame, using required sites in competing frames left 103,821 leaves. Including the limit on available outside sites left 103,780. Each cut subtree counts as one leaf. The extra test saved 41 leaves on this sample. Its effect on the entire search is unmeasured. [Three inputs](pilot/words.txt) · [Per-word measurements and witnesses](pilot/results.json)

The following reproduces the pilot after preparation. The measurement script uses Python 3.10 or later. To verify the example from source, repeat the Lean verification command above with `--target AffineBranchWitness101`. The scored frames use the square count first and the quartic count to break ties, following the earlier affine normalization. [Normalization](../cyclic101-final-certificates/lean/RepresentanteAfimDeMaiorIntersecao.lean) · [Clean 29-module rebuild](receipts/clean-witness.log)

    /path/to/pages-work/producer 31 18 9 pilot/words.txt /path/to/pages-work/pilot.jsonl
    python3 pilot/measure.py /path/to/pages-work/pilot.jsonl /path/to/pages-work/pilot-results.json
