# Six quartic tests for the known optimal sets modulo 101

The sixteen representatives below have 31 points each and contain no four-term progression of nonzero step in the cyclic group of order 101. Their affine orbits contain 161,600 distinct subsets. For a four-term-free set of at least 31 points, six tests suffice to recognize membership in the union of these orbits. Six is the minimum for the family of tests defined here. [Sixteen representatives and the earlier exhaustive classifications](https://github.com/igor9silva/open-math-agents/tree/3d514815acabb70937267b5f7eb5344acc0d3846/research/erdos142/optimal-31-mod-101)

For a set B, form the 25-bit integer whose bit j records whether 16ʲ mod 101 belongs to B, starting with j = 0. An eligible word has at least nine set bits and is the smallest of its 25 cyclic rotations. Its test accepts A if some affine image B = uA + v with u nonzero has precisely that word and contains at least 18 nonzero squares. The square condition counts the intersection with the 50 quadratic residues.

| Word in decimal | Affine classes recognized, numbered 0 to 15 |
|---|---|
| 346085 | 0, 1 |
| 1279737 | 12 |
| 2317609 | 14, 15 |
| 2511215 | 13 |
| 2845283 | 2, 3, 4, 5, 7, 8, 9, 10 |
| 3320181 | 6, 11 |

Every model passes at least one of these six tests. For the converse, a complete search tree for each word bounds every free completion or gives its exact set of 31 residues. The table uses the six-word cover with smallest total certificate among the six-word covers, 38,274 terminal nodes. The six representatives numbered 0, 2, 6, 12, 13 and 14 certify optimality. No eligible word occurs for two of these representatives, so any such cover requires at least six words. [Words, witnesses and packing](six-tests.json)

Among all affine images of the sixteen sets, exactly 868 placements pass the square and quartic thresholds in normalized coordinates. They involve 564 different words. For these words, the exhaustive trees contain 9,471,568 bounds on the whole set, 3,597,323 bounds on its square intersection and 868 explicit completions. A second C++ program rebuilds the progression constraints and checks all 13,069,759 leaves. A separate Python reader matches every explicit completion to its predicted 101-bit set at the same word. Another orbit calculation uses 101 centers and four multiplicative cosets and checks all tuples of model, multiplier, translation, square count and set. [Affine placements](affine-placements.json) · [Per-word verification](reconciled.json) · [Independent cover calculation](cover_words.py)

Any additional affine class of free sets with at least 31 points would have to avoid all 564 tests. Proving by this method that every such set belongs to the sixteen orbits also requires checking the complementary cases. The earlier global C++ computations, the soundness of the classification checker in Lean, and the ordinary Lean proofs of selected words are available separately. The finite recognition and minimality results above have executable certificates; this snapshot uses those results for the six tests. The asymptotic question in Erdős #142 remains open. [Classification checker in Lean](https://github.com/igor9silva/open-math-agents/tree/c9e9e7831464d99d1f1fbfb75849d1f319ffabfc/research/erdos142/cyclic101-classification-checker) · [Earlier ordinary Lean certificates](https://github.com/igor9silva/open-math-agents/tree/c198434f09e8ca4868a23409aef24ba529bb0144/research/erdos142/recognizing-large-sets-mod-101) · [Erdős #142](https://www.erdosproblems.com/142)

## Reproduction

Run `python3 reproduce.py --models-only` for the incidence table, covering family and matching lower bound. This mode reuses the recorded tree sizes to break ties between minimum covers. Run `python3 reproduce.py` for the full regeneration and verification, with Python 3.10 or later, a C++17 compiler supporting 128-bit integers, and about 1.5 GB of temporary storage. Add `--out DIRECTORY` to retain the certificates. The verifier compares all counts and the SHA-256 digest of the complete binary forest against the published receipt.
