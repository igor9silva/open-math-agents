# Exact extension capacity 30 for 5,050 affine images of a twelve-point core

Let C = {±1, ±9, ±16, ±24, ±26, ±31} in the residues modulo 101. The largest four-term-progression-free subset containing C has exactly 30 elements. Every invertible affine image of C has the same extension capacity. At least 5,050 distinct such images occur, and the ± symmetry identifies the other choices of multiplier with these same images. [Exact fixed-core theorem](lean/Nucleo30Result.lean) · [5,050-entry family](lean/CapacidadeAfim30.lean)

This is a conditional upper bound on sets forced to contain the specified core. The verification includes an explicit 30-point witness and its containment, freeness and size. For the upper bound a branching certificate is divided into 134 subtrees. Each leaf partitions possible extension points into groups whose joint contribution is bounded. Lean proves the soundness of this check, replays all subtrees and assembles their root. The orbit proof certifies distinctness and transports both the witness and the upper bound. [Soundness of the group check](lean/VerificaGrupos101.lean) · [Affine transport](lean/TransporteDaCapacidade.lean) · [Distinct images](lean/OrbitasDaSegundaRaiz.lean)

A different twelve-point core has exact capacity 28. Two independent exhaustive C++ enumerations classify the 31-point maximum sets; the two conditional bounds rule out both of these core families in such a set. [28-point core](https://github.com/igor9silva/open-math-agents/tree/c26b49ec73af79f2647706437b34ccd197e98a58/research/erdos142/exact-core-capacity-28) · [Independent classification](https://github.com/igor9silva/open-math-agents/tree/df5f4c11a00459779dc2e36e48d087523d12578d/research/erdos142/independent-31-enumerations)

For a fresh source-only build and independent kernel replay, use formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with Lean 4.33.1, then run the following from the extracted directory. Verifying the branching certificates takes several hours on a single process. [Dependency manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
