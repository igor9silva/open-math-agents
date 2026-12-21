# Hexagon preprints

This archive records the versions deposited through 20 December 2026. Hexagon submission dates establish the order of the deposits. They do not establish priority in the literature or certify peer review. Both records identify [Igor Silva](https://orcid.org/0009-0000-0660-5236) and license the manuscripts under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software and third-party material retain their original terms.

## 5 December 2026 · [2612.00512v1](https://hexagonmath.org/2612.00512v1)

**The largest sets avoiding four-term arithmetic progressions modulo 101**

Igor Silva · Sole author and submitter · [PDF](2612.00512v1/2612.00512v1.pdf) · [LaTeX source](2612.00512v1/source.zip) · [Record snapshot](2612.00512v1/record.html.txt)

The largest set has 31 residues. The 161,600 labelled solutions fall into 16 classes under affine transformations. This is the first deposit located under Silva's ORCID. The record describes a mix of human and AI writing and reports that a person checked and understood all parts.

The archived TeX file matches the local manuscript exactly. The paper cites [revision 524fdd49](https://github.com/igor9silva/open-math-agents/tree/524fdd4985a2a55780e5ed8056382166126d19b3/research/erdos142). Both [the certificate audit](../cyclic101-final-certificates/README.md) and [the two independent enumerations](../independent-31-enumerations/README.md) have the same Git trees here as in that revision. See the [original research release](https://github.com/igor9silva/open-math-agents/releases/tag/erdos142-mod101-2026-12-01) for the supplement.

## 20 December 2026 · [2612.04823v1](https://hexagonmath.org/2612.04823v1)

**The asymptotic order of the prime plateau in mixed van der Waerden numbers**

Danil Pokulevskii and Igor Silva · Submitted by Pokulevskii · [PDF](2612.04823v1/2612.04823v1.pdf) · [LaTeX source](2612.04823v1/source.zip) · [Record snapshot](2612.04823v1/record.html.txt)

This is the first joint Hexagon deposit located for these authors. Pokulevskii proved the matching bounds and prepared the manuscript. Silva developed the initial structural lemmas and formalized the main result in Lean. The plateau grows on the order of p/log p. Its exact leading constant remains open.

The submitter reported primarily AI-generated text and no part both checked and understood by a human. Lean checks the mathematical endpoint. It does not certify every line of the manuscript or establish human understanding.

The ten source files, including the generated bibliography, match the reviewed local build of [03ce6ab](https://github.com/555tery/quandle-orbit-series/tree/03ce6abfef2514c88f685504b9091c53ef368a79/ams-revisions/prime-plateau). [Submission confirmation](https://github.com/555tery/quandle-orbit-series/pull/139#issuecomment-7886338595).

Use the [archived Lean package](2612.04823v1/lean-d3c3f157.zip) for the version cited in section 6. It includes the 209 files of [prime-row-rigidity at d3c3f157](https://github.com/igor9silva/open-math-agents/tree/d3c3f1575f61fd8672ee5406b770d80e53fa118b/research/erdos142/prime-row-rigidity) and the two external modules pinned by that revision. Its manifest covers 195 modules, including those two. The newer research directory has a different manifest. The two endpoint theorems are `Erdos142Adaptive.two_sided_wait` and `Erdos142Adaptive.prime_wait_isTheta` in `lean/OrdemDaEsperaNosPrimos.lean`.

For a proof replay, unpack that ZIP into a fresh directory, enter it and run the following command using Lean 4.33.1 and a prepared [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).

```sh
python3 prime-row-rigidity/verify.py /path/to/formal-conjectures --community-sources community
```

## Archive checks

[BibTeX](hexagon.bib) · [SHA-256 inventory](SHA256SUMS) · [Offline verifier](verify.py)

Each version directory retains the PDF and source ZIP exactly as distributed by Hexagon. The HTML snapshots use a text extension so they can be inspected without running site scripts. From this directory, `python3 verify.py` checks the inventory, both source packages, the adjacent certificate manifests and the pinned Lean sources. It does not recompile Lean or rerun the searches.

For a subsequent deposit, preserve the current version directories, add the new version ID and its artifacts, and update the index, bibliography, checksums and verification cases together.
