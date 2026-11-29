# How far can a single set follow the finite optima?

Write rₖ(n) for the largest size of a subset of [1,n] free of k-term arithmetic progressions of positive step. Suppose a single progression-free A satisfies rₖ(n) ≤ c |A ∩ [1,n]| for every n. Lean proves that c ≥ 5/4 for k = 3 and c ≥ 9/8 for k = 4. These inequalities apply to every A, including infinite sets.

For three terms, every free set has at most three points through 5 or at most four through 9. The separate finite optima are at least four and five. The factor 5/4 can be attained simultaneously through every cutoff up to 9. For four terms, every free set has at most three through 5 or at most eight through 13. The corresponding optima are at least four and nine. The set {1,2,3,5,6,8,9,10} attains factor 9/8 simultaneously through 13. The general problem of the best factor on all prefixes remains open here. [Three-term proof and witness](lean/ObstrucaoEmDoisPrefixos.lean) · [Four-term proof and witness](lean/ObstrucaoDosQuatroTermos.lean)

The finite certificates use the kernel to check small subsets and explicitly connect the calculation to the interval extremal function used by the marathon. The constants for the two finite horizons concern simultaneous performance and carry no claim of historical priority. [Original Erdős problem](https://www.erdosproblems.com/142) · [Previously checked infinite constructions](https://github.com/igor9silva/open-math-agents/tree/3f6b01a4425af0abde85d8b8440036dd2f6e106a/research/erdos142/uniform-infinite-approximation)

From this directory use Lean 4.33.1 and the prepared formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The verifier checks the pinned source hashes, rebuilds in a fresh directory and independently replays the modules. [Manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
