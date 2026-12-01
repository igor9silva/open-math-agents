# Parallel triples in four-term-progression-free sets modulo 101

Igor Silva · Working manuscript · 1 December 2026

Fix a nonzero step and count the starting points of three-term progressions with that step. On the cycle of order 101, nine is the maximum among sets avoiding a four-term progression in every direction. An extremizer has exactly 27 points and is unique up to translation and reflection for the prescribed step. With 28 or 29 points the maximum falls to eight, and with 30 or 31 it falls to seven. On the integer line, the shortest intervals supporting eight and nine triples have 46 and 55 positions. [Read the paper](parallel-triples-modulo-101.pdf)

## Reproduce the enumerations

Run the following command here with Python 3.10 or later and a C++17 compiler supporting unsigned 128-bit integers (Clang or GCC). It creates a new subdirectory in the output directory, compiles all four programs and compares their outputs with the archived files. The enumeration requires no downloaded data.

    python3 reproduce.py ../parallel-triples-check

- `enumerate.cpp` uses cyclic bit rotations and visits every admissible family with a distinguished start at zero. `incidence.cpp` builds forbidden hyperedges directly on all 101 labelled starts. The sorted lists at sizes eight and nine coincide in both searches. The 5,889 lines of the catalogue list translation representatives as a cardinality followed by a decimal integer mask. Bit x of the mask records the start at x. [Catalogue](data/catalogue.txt) · [Rooted counts](data/counts.txt) · [Labelled incidence counts](data/incidence.txt)
- `complete.cpp` examines admissible extensions of each starting union. `audit.py` independently enumerates subsets using all residual forbidden progressions. A final equality test counts each occupied set with exactly eight starts once modulo translation. [Completed counts](data/completion-counts.txt) · [Independent audit](data/audit.txt)
- `intervals.cpp` and `interval_audit.py` classify the possible start sets on intervals of 45, 46, 54 and 55 positions. The audit checks saturation inside the two shortest intervals. `windows.py` computes the shortest cyclic windows containing each kind of family using all invertible multipliers. [Integer cases](data/interval-audit.txt) · [Cyclic windows](data/windows.txt)

## Replay the Lean proofs

The Lake manifest pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With that Lean toolchain installed, initialize the Mathlib dependencies in this directory and run the checks below. An existing built project with the same pins can be passed as the first argument of `verify_lean.py`.

    lake exe cache get
    python3 verify_lean.py . ../parallel-triples-lean --jobs 1

The verifier creates a fresh directory, regenerates the certificate sources, checks each module, and calls the Lean distribution's `LeanChecker.replayFromImports` on each one. The cyclic nine-start tree uses 4,479 prefix coloring exclusions, with an explicit forbidden progression attached to every conflict. Three terminal branches force saturated copies of the displayed example. The exact nine-start classification, the 202 labelled sets at a prescribed step, and the 10,100 affine images follow in the ordinary kernel.

The eight-start certificate branches on candidate starts and occupied points. The resulting 35,801 terminal colorings exclude any free set with at least eight starts and at least 30 points. `SharpProfile.lean` combines the two cyclic certificates with constructions for every size and proves the exact maximum for each nonzero step and each cardinality from 0 to 31. The complete multiplicities of eight-start sets come from the independent exhaustive searches. [Profile theorem](SharpProfile.lean) · [Certificate](data/eight-tree.txt)

To regenerate that tree independently, compile `eight-producer.cpp` with `c++ -O3 -std=c++17`, run the executable with a new output filename and compare it with `data/eight-tree.txt`. The Lean proof checks every split and incompatibility in the supplied tree.

The integer interval classification uses ordinary kernel reduction on finite color certificates. A prospective start outside the listed classes is impossible. Inside a class, any two distinct starts jointly force a forbidden progression. At each minimum both ends of a shortest interval must lie in the chosen triples. Anchoring the corresponding first and last starts reduces the equality search, and saturation forces the whole occupied set at each surviving leaf.

- `TwoRows.lean` proves the exact six positive-integer displacement relations for two triples. `TwoRowsField.lean` proves the signed version in every field of characteristic different from two and three, including the rationals and all prime fields of order at least five.
- `ParallelTriples101.lean` proves the packing inequality, checks cyclic examples at sizes 27 through 31 and proves saturation of the displayed nine-start set. `BalancedCyclicWindows.lean`, `CyclicNineCore.lean`, `CyclicNineNormalization.lean`, `OrbitCounts.lean` and `CyclicNineSharp.lean` give the full ordinary-kernel proof at nine starts for every nonzero step. The catalogue and completion counts for eight starts use the two independent searches. [Cyclic certificate statistics](data/balanced-nine-search.txt)
- `IntervalTriples.lean`, `IntervalColoring.lean` and `EndpointClasses.lean` prove the soundness of the interval checks. `IntervalWitnesses.lean` checks the constructions. The generated theorems `bound45`, `bound54`, `equality46` and `equality55` quantify over every positive step and every eligible finite set. `SlidingTriples.lean` extends the local bounds to translated blocks of any multiple of the corresponding length. [Reproduction record](VERIFICATION.txt)

## Count unit-step triples on all integer intervals

Let U(N) be the largest number of triples of consecutive integers in a four-term-progression-free subset of {1, ..., N}. The elementary comparison 3U(N) ≤ r₄(N) ≤ 5U(N) + 2 holds for every N. The separate Lean proof uses the extremal function from the Formal Conjectures project. With Lean 4.33.1 on the path, run the following against the built checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [Proof](formal-conjectures/UnitTripleComparison.lean) · [Verification record](formal-conjectures/verification.txt) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)

    python3 formal-conjectures/check.py /path/to/formal-conjectures ../unit-triples-replay

## Typeset the manuscript

Run `tectonic parallel-triples-modulo-101.tex`, or run XeLaTeX twice on the same source. The vector figure is included in the directory. To redraw it, run `python3 figure.py <output-directory>` with ReportLab installed. [LaTeX source](parallel-triples-modulo-101.tex) · [Vector figure](nine-triples.pdf)

The companion manuscript gives the maximum cardinality and the 16 affine classes at order 101. This paper counts parallel triples, a different extremal statistic. The six sufficient integer obstructions were stated in the marathon reduction by RGerhardt-Pressmind. rgoldman73-dev contributed a proof of sufficiency. OpenAI Codex helped with this investigation, the computer searches, the proof formalization and the manuscript. [Companion paper](https://igorsilva.pro/modulo-101) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/100387) · [Sufficiency proof](https://github.com/lefttosolve2/open-math-agents/pull/161254)
