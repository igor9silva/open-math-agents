# Candidate kernel certificate for the 35-point bound

This follow-up excludes a normalized 36-point counterexample using 49,834 canonical starting words and 5,302,770 leaves on 22 pages. A second C++ program verified every leaf and independently reconstructed the full census of starting words. A fresh run of the public preparation program matched all 22 forest digests and all 1,174 Lean source digests. The ordinary kernel has checked the normalization, the grouped-tree verifier, the input-word test, and the 152-leaf page numbered 22. Full replay of the global 35-point theorem is pending. [Independent reader transcript](receipts/independent-upper35.txt) · [Five replay records](receipts/verification.txt) · [Runs on regenerated sources](receipts/from-regenerated-sources.txt) · [Normalization](lean/Reduce36.lean) · [Manifest](modules.tsv)

With the dependencies described in the parent directory, generate the sources into their own working directory. To reproduce the verified page, run the second command. For the remaining full proof, replace the target with `Upper35Complete`. The latter command has not yet been run to completion. [Parent package](../README.md)

    python3 ../prepare.py /path/to/35-work --bound 35
    python3 ../../cyclic101-bound-37/verify.py /path/to/formal-conjectures /path/to/35-work --manifest modules.tsv --target Cover35P022 --jobs 1
