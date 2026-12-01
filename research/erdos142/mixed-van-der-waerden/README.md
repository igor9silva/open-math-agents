# Mixed van der Waerden numbers at prime length with two extra colors

Igor Silva · Working manuscript · 1 December 2026

For every prime p greater than three, the least interval length forcing a p-term progression in the distinguished color or two sites of any other common color, with p+2 colors available, is p(p−1)+3. This proves Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi (2018). For example, with p=7 there is an avoiding coloring of 44 sites using nine colors. Every coloring of 45 sites forces the stated pattern. [Paper](mixed-van-der-waerden.pdf) · [Original conjecture](https://doi.org/10.1216/RMJ-2018-48-3-885) · [Research discussion](https://github.com/lefttosolve2/open-math-agents/pull/116939)

## Reproduce the proof

The supplement contains the complete 256-module dependency closure of the published theorem together with a further module connecting the threshold directly to interval colorings. The verifier fetches the two hash-pinned community files from the original contributors. It checks the 257 modules in an already built checkout of Formal Conjectures at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Lean 4.33.1 on the path. The verifier checks every source digest, compiles in a fresh directory and independently replays the modules. [Source manifest](modules.tsv) · [Published theorem](lean/ConjecturaDeMaran.lean) · [Coloring theorem](lean/ColoringThreshold.lean) · [Verification record](VERIFICATION.txt)

    python3 verify.py /path/to/formal-conjectures --jobs 1

The source manifest records the revisions and digests of the two community inputs. For an offline replay, place those exact files in a directory and pass its path with `--community-sources`. witeg4 contributed the product construction. Connor Anderson contributed the seven-term formalization. The same 256 earlier modules were compiled and replayed as part of the 387-module research archive on 30 November. On 1 December the sources and replay records were reconciled and the endpoint theorem and the new coloring theorem were each compiled and independently replayed. [Earlier source archive](https://github.com/igor9silva/open-math-agents/tree/57168cdcf572c68fdd618d4c6ca8274d77ac47e1/research/erdos142/prime-row-rigidity)

## Reproduce the finite cases

With Python 3.10 or later and a C++17 compiler, run the following command. It enumerates the short singleton traces at six primes, compares two divisor-cover algorithms, verifies the least-common-multiple tests, and checks all ten primes through 37 by two different interval searches. The second search also builds and checks examples at the lower endpoint. [Transcript](FINITE-CHECKS.txt) · [Python implementation](frontier_check.py) · [Search by residue lines](ray_search.cpp) · [Search by adjacent rows](band_search.cpp)

    python3 frontier_check.py --small-search --band-search

Typeset `mixed-van-der-waerden.tex` with Tectonic or XeLaTeX. The vector figure is supplied. Running `python3 figure.py` with ReportLab installed redraws it. The paper includes the contribution of 555tery, who supplied a different endpoint argument for the primes 29, 31 and 37. OpenAI Codex assisted with the arguments, searches, formal verification and manuscript. [Collaborator's argument](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263293415)
