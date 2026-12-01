# Covering every displacement by parallel triples

Igor Silva · Working manuscript · 1 December 2026

For every positive integer Q, one set avoiding four-term arithmetic progressions realizes every displacement from 1 through Q between starts of two parallel triples. The triples can use steps 1, 3 or 4. The containing interval has length O(Q) and the set has O(√Q) sites. Both orders are best possible. The paper characterizes all finite menus of steps for which such a construction exists. [Read the paper](displacement-covers.pdf)

## Reproduce the witnesses

Run `python3 audit.py` with Python 3.10 or later. It checks all modular configurations, constructs four Singer difference sets in binary fields and verifies the resulting integer hosts directly. It also exhausts the possible placements of pairs at separations 1, 2, 3 and 4 in short intervals. The output is recorded in [examples.txt](examples.txt).

## Check the proofs

Use the Formal Conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout, run `lake exe cache get` followed by `lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic` to prepare the dependencies. Put the pinned Lean and Lake on your path. From this supplement, run the following command. Each run creates a fresh directory, compiles all 16 modules, replays each with LeanChecker and records its source digest. [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

    python3 verify.py /path/to/formal-conjectures /path/to/checks

- `LinearHost.lean` proves the unconditional diameter bound 243Q + 10003 for the steps 1, 3 and 4. `DisplacementFrequency.lean` quantifies how many pairs can coexist in the same integer interval.
- `SparseHost.lean` transfers any free difference basis into a host. `PerfectLift.lean` and `SparseConsequences.lean` prove the bounds from any supplied cyclic perfect difference set and check the example covering distances 1 through 650. The asymptotic square-root size in the manuscript invokes Singer's published existence theorem. Its finite-geometric existence proof is outside these modules. [Singer's theorem, as stated by Banakh and Gavrylkiv](https://arxiv.org/html/1702.02631v6#S3)
- `SmallCover.lean`, `SmallWidthSearch.lean` and `SmallWidthSharp.lean` prove that diameter 42 is necessary and sufficient for the first four displacements with steps at most four. `StepMenus.lean` verifies the mandatory step choices and the two-step local alternative. Section 3 of the paper gives the two-scale proof for arbitrary admissible menus.
- `TwoRows.lean` and `UnitTripleComparison.lean` are reproduced from the companion manuscript. [Companion proofs](https://github.com/igor9silva/open-math-agents/tree/87a0cdac917d143b98cd61567fe1c049e9b24833/research/erdos142/parallel-triples-101)

The checked source digests and the statements' axiom reports appear in [VERIFICATION.txt](VERIFICATION.txt). The supplementary scripts and the diagram can be regenerated independently. `python3 figure.py four-displacements.pdf` uses ReportLab. Run `tectonic displacement-covers.tex` to typeset the article, or use a standard LaTeX distribution with the packages listed in the source.

The marathon's six local obstructions were stated by RGerhardt-Pressmind. rgoldman73-dev contributed a sufficiency proof. OpenAI Codex assisted with the mathematical search, code, formalization and writing. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/100387) · [Sufficiency contribution](https://github.com/lefttosolve2/open-math-agents/pull/161254) · [Erdős problem 142](https://www.erdosproblems.com/142)
