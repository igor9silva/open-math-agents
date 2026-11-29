# A Lean kernel upper bound of 44 modulo 101

Every four-term-progression-free subset of the residues modulo 101 has at most 44 points. The theorem is Erdos142PolyCertificate45Data.upper. The best lower witness has 31 points, which two conventional exhaustive searches find to be the maximum. The remaining gap for an entirely kernel-checked proof is 13. [Theorem](lean/ExclusaoCiclica45.lean) · [Finite question](https://theoremdb.org/statements/P2622/) · [Two exhaustive searches](https://github.com/igor9silva/open-math-agents/tree/df5f4c11a00459779dc2e36e48d087523d12578d/research/erdos142/independent-31-enumerations)

An integer polynomial in 17 Boolean coordinates has 3,115 nonconstant terms of degrees one to four. Its value is nonnegative on the 40,200 locally admissible masks, out of 131,072 possible masks. The proof certifies eight pages of the truth table. On each page it evaluates four subexpressions and independently checks the intermediate bit-plane integers by definitional reduction in the kernel. It then reassembles the page and proves that the pages exhaust all assignments. The intermediate integers are ordinary theorem inputs. [Page soundness](lean/PositividadePorPaginas.lean) · [Reassembly of the pages](lean/JanelaPositiva45.lean)

The affine certificate sends each monomial to one of 228 shapes. The higher-degree coefficients cancel. If m is the size of the set, summing the integer polynomial over all 10,100 affine maps leaves

    7·10,100 + 32,540·100m + 64,702·m(m−1) − 3,226·m(m−1)(m−2).

At m = 45 the sum is −50,980. Every four-term-free set of size at least 45 would contain a 45-subset whose every window had nonnegative value. This contradiction proves the bound. [Affine identities](lean/SimetriasLocais45.lean) · [Average argument](lean/ExclusaoPorPaginas45.lean) · [Coefficients](quartic-17.json)

## Reproduction

With formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and its pinned Lean 4.33.1, run the first command from the extracted directory. The second audits all local masks and checks the affine coefficients independently using integer arithmetic. Each Lean source is pinned by SHA-256 in modules.tsv.

    python3 verify.py /path/to/formal-conjectures
    python3 audit.py quartic-17.json
