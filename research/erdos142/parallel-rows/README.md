# Arithmetic progressions in the union of two parallel rows

Igor Silva · Working manuscript · 1 December 2026

Two finite arithmetic progressions have the same step. What is the longest progression in their union? Theorem 1 gives the exact answer for any positive row lengths, step and starting displacement. Only integral and half-integral shifts in units of the row step can give a progression longer than both rows. For two rows of length k−1 the entire list of forbidden shifts is the same at every pair of target lengths 2m and 2m+1, for m ≥ 2. [Read the paper](parallel-rows.pdf)

## Verification

The Lean modules prove the all-length obstruction, its even–odd coincidence and the exact threshold for unequal rows. They also prove that the closed maximum is attained, count the insufficient menus by their primitive shapes, and characterize every period of the counting increments. Lean verifies the count of 168 at length four and the least period of 120 at length six. Python independently generates the numerical table. [Unequal-row criterion](UnequalClassification.lean) · [Attained maximum](Longest.lean) · [Counting formula](StepCount.lean) · [Least period](StepPeriod.lean) · [Source hashes and axiom reports](VERIFICATION.txt)

Use Lean 4.33.1 and a Lean project with the Mathlib dependency at `0df444a360eaa60ab8c11dca51a86af692955474`. One such project is Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Obtain its compiled dependencies with `lake exe cache get` and put its pinned Lean and Lake on your path. From this supplement, compile and replay all eleven modules in a fresh directory.

    python3 verify.py /path/to/formal-conjectures /path/to/checks

Each module is replayed with LeanChecker. The verification record gives the SHA-256 digest of every checked source and the axioms reported for each main declaration. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

## Independent checks

Run `python3 audit.py` with Python 3.10 or later. It compares a direct search of the integer sets against the formulas in 26,862 equal-row and 190,806 unequal-row instances. It also enumerates primitive shapes for target lengths up to 13, and checks the first four rows of the count table independently from the common marks. The expected output is in [examples.txt](examples.txt).

The vector figure can be regenerated with `python3 figure.py two-rows.pdf` and ReportLab. The TeX source and vector figure are sufficient to compile the paper with Tectonic or a standard LaTeX distribution. [LaTeX source](parallel-rows.tex)

The four-term special case originated with the six sufficient relations of RGerhardt-Pressmind. rgoldman73-dev contributed a sufficiency proof. OpenAI Codex assisted with the mathematical search, code, formalization and writing. [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/100387) · [Sufficiency proof](https://github.com/lefttosolve2/open-math-agents/pull/161254) · [Four-term displacement paper](https://github.com/igor9silva/open-math-agents/tree/2f96142e8f9772be6a85b6dbb9e6ebb01e8ce5c1/research/erdos142/displacement-covers)
