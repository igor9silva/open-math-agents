# A certificate checker for the sixteen affine classes modulo 101

Let $A$ be a subset of the field with 101 elements. A four-term progression here has a nonzero common difference. Two sets belong to the same affine class if one is obtained from the other by $x\mapsto ux+v$ with $u\ne0$.

The Lean theorem `Erdos142ClassifiedForest.large_of_complete` states that if the supplied register covers every required starting word, every progression-free set of size at least 31 has size exactly 31 and belongs to one of sixteen explicit affine classes. The representatives and their 161,600 distinct images were verified separately. The result is conditional on completing the full register. [Representatives and orbit counts](https://github.com/igor9silva/open-math-agents/tree/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101)

## What an entry proves

The initial word fixes which of the 25 nonzero fourth powers lie in the set. A decision tree splits on additional residues. At every terminal node the checker accepts one of three conclusions. Either the whole set has at most 30 points, its intersection with the nonzero squares has at most 17 points, or the path forces a particular affine image of a published representative. For an explicit image, Lean checks the representative, multiplier, translation and containment in the path. Each representative is saturated, so no proper progression-free superset can contain it. These conclusions and the theorem assembling them were checked in the ordinary Lean kernel.

The initial catalogue has 143,926 words of weight at least nine, including 46,185 of weight exactly nine. A Lean program independently compared all 128 pages of the generated catalogue with `required9`. The theorem `in_required9` proves that every eligible normalized set occurs on its page. The binary reader computes an affine lookup table to find parameters for explicit leaves. The soundness proof checks those parameters independently of how the lookup found them.

For the starting word 1702345, a separate ordinary Lean proof checks all 1,453 leaves, including the explicit model on row 117. Its theorem applies to any progression-free set with at least 31 points, at least 18 nonzero squares, and this exact quartic word. Every such set belongs to the sixteen-class family. [Kernel theorem and literal certificate](lean/CasoQuartico1702345.lean)

## Reproduction

Use Lean 4.33.1 and a built checkout of the pinned formal-conjectures project. The command checks the source digests, compiles each theorem, independently replays it in the kernel and then runs the concrete examples. [Pinned environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source digests](modules.tsv)

    python3 verify.py /path/to/formal-conjectures --endpoint CasoQuartico1702345 --jobs 2 --search examples

The examples have starting words 3758931, 1702345 and 447249. Together they contain 52,798 terminal nodes, including four explicit affine images. The negative controls remove an explicit leaf marker and request an unrestricted conclusion from an incomplete catalogue. The program also supports `--search all`, which streams the entire C++ forest into the Lean checker and accepts the global conclusion only if full coverage succeeds. The reader consumes each tree as the producer writes it and keeps the coverage register in memory.

`classify_parts.py` runs the independent C++ certificate reader and preserves per-part hashes. `make_kernel_example.py` converts an individual binary search tree to ordinary Lean literals for a separate kernel replay. A successful run of the Lean executable on a concrete file and an ordinary kernel replay of the corresponding literals are recorded separately. [Public Erdős #142 discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019)
