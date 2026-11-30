# Four-term arithmetic progressions modulo 101

The maximum size of a subset of ℤ/101ℤ containing no four-term progression of nonzero step is **31**. Exactly **16 affine classes** attain it, giving **161,600 labelled sets**. This directory archives the complete independent certificate audit of this classification, the exact capacity of every cyclic window and several ordinary Lean theorems. The unrestricted asymptotic formula in Erdős #142 is open. [Original discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7253744616) · [Finite question P2622](https://theoremdb.org/statements/P2622/)

## Global classification

Two earlier enumerations obtained the same sixteen orbits. Another exhaustive search excluded 32 points. In this audit a separate C++ reader verifies each branch and terminal bound of a different normalized search, checks each displayed affine model and tests the coverage of the required inputs. In each of 1,021 partitions, the reader generates its own expected starting-word set. A Python program independently reconstructs all the affine images and checks the number of positive leaves in each individual partition. [Earlier enumerations](../independent-31-enumerations) · [Reader](forest/CheckSquareCertificates.cpp) · [Independent reconciliation](check_audit.py)

| Quantity | Complete audit |
| --- | ---: |
| Required canonical words | 143,926 |
| Words of weight nine | 46,185 |
| Words supporting a normalized 31-set | 564 |
| Leaves bounded by their square intersection | 707,173,826 |
| Leaves bounded by their total size | 1,733,114,387 |
| Explicit normalized placements | 868 |
| Total leaves | 2,440,289,081 |
| Total transient certificate bytes | 278,195,689,828 |

Part i comprises words w with w mod 1021 = i. The SHA-256 digest of every transient tree file is in the table. The trees can be regenerated one part at a time. A repeated run of part 13 from the staged sources gave the same certificate bytes. The entire 4 MiB starting bitmap was checked by a Lean program against all 128 pages of its formal definition. [All partition digests](forest/partitions.tsv) · [Totals](forest/summary.json) · [Starting-word receipt](forest/starting-pages.txt)

The ordinary Lean kernel proves that a complete register of accepted roots implies the global classification. It also checks the sixteen representatives and their distinct affine images. The concrete computation covering all 143,926 roots was completed in C++. A full ordinary-kernel proof of their concrete register remains outstanding. [Formal closure theorem](lean/LivroDeClassificacao101.lean) · [Global streaming Lean reader](../cyclic101-classification-checker)

## Six patterns and all short windows

For any free set A with at least 31 points, the ordinary kernel proves that A belongs to the sixteen orbits if and only if some affine image has at least 18 nonzero squares and its nonzero fourth-power intersection has word 191315, 1279737, 1481521, 1553171, 2238971 or 2845283. The last word has 19,705 concrete leaves in the literal proof. Among eligible rotation-minimal words of weight at least nine, six tests are necessary. The latter lower bound uses the separate disjointness and covering calculation. An independent Lean executable checked all 13,069,759 leaves for the 564 positive words and rejected the incomplete-coverage control. [Unconditional six-word theorem](lean/SeisPalavrasAfins101.lean) · [Literal root](lean/CasoQuartico2845283.lean) · [Minimality certificate](../cyclic101-six-quartic-tests)

Let C(w) be the largest size of a cyclically free set in [0,w). We publish C(w) for all 0 ≤ w ≤ 101. Exact search establishes C through width 66. Under the complete affine classification, the minimum widths of the sixteen orbits give C(w) = 30 at widths 66 through 75 and C(w) = 31 at widths 76 through 101. The ordinary kernel checks this implication and its lower witnesses. [Data](windows/resultados.json) · [Window theorem](lean/PerfilFinalDasJanelas101.lean)

| Size | First width | Tight sets in the fixed window | Largest common part with an affine 31-set | Minimum deletions and insertions |
| ---: | ---: | --- | ---: | --- |
| 28 | 58 | two reflections | 19 | 9 and 12 |
| 29 | 62 | two reflections | 19 | 10 and 12 |
| 30 | 66 | two reflections | 24 | 6 and 7 |

At exactly 50 of the 102 widths, no window maximum can be extended to a 31-point set. At the other 52 widths at least one can. The largest deficit between the unrestricted window and a subwindow of a 31-set is three, precisely at widths 50, 51, 53 and 54. A separate sweep of all 161,600 labelled sets agrees with both the cyclic-sliding calculation and the previously checked Lean occupancy table. [All 102 deficits](windows/extension-gap.json) · [Independent calculation](extension_gap.py)

Each tight set is inclusion-maximal on the full circle. For each missing site, the ordinary Lean proof verifies an explicit progression created by that insertion. The overlap computation checks every affine map in two ways, by bit intersection and by cyclic convolution. The ordinary kernel also checked the exact number of deletions and insertions needed to reach the union of the sixteen orbits for all three shapes. [Sharp affine distances](lean/DistanciasExatasDasJanelas101.lean) [Saturation theorem](lean/TresJanelasSaturadas101.lean) · [All attaining parameters](windows/resultados.json)

The ordinary kernel checked all 170 lower witnesses across the two window tables, including the two empty windows. Every one of the 168 positive widths gives an unconditional integer-interval inequality using its displayed cardinality. [All witness and transfer theorems](lean/TestemunhasDosDoisPerfis.lean)

For every n ≥ 1 the ordinary kernel verifies r₄(101(n−1)+66) ≥ 30r₄(n), r₄(10201(n−1)+6641) ≥ 930r₄(n), and r₄(9999(n−1)+6502) ≥ 900r₄(n). The 30 occupied residues in width 66 work as digits when replicating any admissible subset of an integer interval. [Three transfer inequalities](lean/TrintaEmSessentaESeis101.lean)

## Reproduction

The Python utilities use the standard library. The C++ programs require a C++17 compiler with unsigned 128-bit integer support. The Lean package uses Lean 4.33.1 and the pinned built formal-conjectures checkout. The source manifest records all 155 local modules. Run the following in this directory. [Pinned formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Source hashes](SHA256SUMS)

    python3 check_audit.py
    python3 check_reader_controls.py
    python3 extension_gap.py
    python3 reproduce_windows101.py --search sample
    python3 reproduce_windows101.py --search all
    python3 verify.py /path/to/formal-conjectures --endpoint SeisPalavrasAfins101 --jobs 2
    python3 verify.py /path/to/formal-conjectures --endpoint TresJanelasSaturadas101 --jobs 2

The first command regenerates the canonical bitmap, checks its hash, reconstructs the known orbits and reconciles every published receipt. The second regenerates the 19,705-leaf tree for word 2845283 and checks it with the independent C++ reader. Changing one bit of an explicit model makes the reader reject the tree. Reusing the valid tree for a larger partition makes it reject the missing roots. The full window run repeats the exclusion at every plateau through width 66 and exhausts all models at widths 58, 62 and 66. The last two commands check source digests, compile the transitive closure from source and independently replay the selected theorems. Omitting the endpoint selects every local module. [Reader control results](receipts/reader-controls.log)

To regenerate the actual forest, run the following. The driver validates each tree with the independent reader before replacing it with a compact receipt. The first command is a smaller end-to-end example. The last command requires completion of every partition and compares every regenerated source and certificate checksum with this publication.

    python3 forest/classify_parts.py --parts 1021 --part 13 --jobs 1
    python3 forest/classify_parts.py --parts 1021 --jobs 4
    python3 check_audit.py --receipts forest/results-1021-a05e260be9623986

The positive-only Lean reader requires covering exactly the 564 specified required words, including any explicit models each allows. Its input can be generated from the same public producer.

    c++ -O3 -std=c++17 forest/producer.cpp -o /tmp/erdos142-final-produce
    /tmp/erdos142-final-produce 31 18 9 positive-roots.txt positive-trees.bin packed-classification
    python3 verify.py /path/to/formal-conjectures --endpoint FechoDasFatiasAfins101 --positive-forest positive-trees.bin --jobs 2

## Mathematical checking of window refutations

A general kernel theorem explains the Boolean encoding of a window by prefix counts. An accepted clause follows from a progression obstruction, a cycle of valid counting inequalities, a specified excluded model or one of the case assumptions. The final theorem also proves coverage when the cases split on selector variables. The executable reader accepts the semantic explanation and the LRAT refutation of **the same parsed clause array**. The included width-four example uses seven clauses and three proof actions. Changing a clause reason to a zero-step progression made the checker reject the input. [Formal soundness](lean/CapacidadePorCNFDeJanela.lean) · [Executable reader](CheckWindowCase.lean) · [Replay record](example99/induction.json)

    python3 verify.py /path/to/formal-conjectures --endpoint CapacidadePorCNFDeJanela --window-case example99/reasons.json example99/4.cnf example99/4.lrat

For modulus 99 the joint mathematical reader verified successive capacity bounds through width 65. The induction receipt includes the model for each positive step and the formula, explanations and LRAT file hashes for every refutation. To repeat it, regenerate the indicated CNF and LRAT files using the companion width-99 package, including the selector partitions beginning at width 63, then run the following with the resulting certificate directory. [Companion 99-window search and certificate generator](../cyclic99-shortest-windows)

    python3 verify.py /path/to/formal-conjectures --endpoint CapacidadePorCNFDeJanela --window-induction ../cyclic99-shortest-windows/widths.txt /path/to/certs 65 induction.json

At widths 58 and 62 modulo 99, the same joint checker excluded every model except the two displayed reflections for that width. Supply the two known models with the explanation generator's --exclude option and pass the resulting JSON, CNF and LRAT file to --window-case. [Shape refutation receipts](example99/shape-refutations.json)

The ordinary proofs for the structural steps, the executable certificate evaluations and the remaining global kernel obligation are recorded separately. [Ordinary replay receipts](ordinary-kernel.txt) · [Source manifest](modules.tsv)
