# Exact simultaneous factors for four and five terms

Let rₖ(n) be the maximum size of a subset of [1,n] without a k-term progression of positive difference. At horizon H we seek the smallest c such that one free S ⊆ [1,H] satisfies rₖ(n) ≤ c |S ∩ [1,n]| simultaneously for all n ≤ H.

For four terms, this minimum is exactly **7/6 for every H from 27 through 38**. The finite search through 27 gives the lower bound. One witness works through 38, and its truncations work at every intervening horizon. The comparison with the true finite optima uses the Lean-checked widths from Wagstaff’s table through length 36 and subadditivity for the last two values. [Four-term theorem and witness](lean/FatorExatoQuatro.lean) · [Wagstaff, 1972](https://doi.org/10.1090/S0025-5718-1972-0325500-5)

For five terms, the minimum is exactly **16/15 for H = 25, 26 and 27**. The witness through 27 has positions 1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,24,25,26,27. In addition to elementary interval bounds it suffices to prove that an ordinary 23-term interval contains at most 16 elements of a five-progression-free set. [Five-term theorem and witness](lean/FatorExatoCinco.lean)

The certificate for the 23-term interval proves that at least seven positions must be absent. At each of 167 interior nodes it selects a five-term progression and branches on which position is absent. At a leaf, previously identified missing positions and pairwise disjoint progressions certify the lower bound. Lean independently checks every step of the 740-state certificate. An explicit 16-point example is also verified among the prefix witnesses. [Soundness](lean/CoberturaPorAusencias.lean) · [Upper bound](lean/CertificadoCincoVinteTres.lean) · [Lower examples and prefix obstruction](lean/FronteiraPara5Termos.lean)

The short interval sizes are classical finite objects. The question addressed here is their simultaneous performance. The global factor for an infinite set can be larger than its finite-horizon minimum. The precise connection is a compactness theorem using the same interval extremal function. [Finite-horizon criterion](https://github.com/igor9silva/open-math-agents/tree/1acd88e7022548f9d8516d43426901cf00b61262/research/erdos142/finite-horizon-criterion) · [Erdős #142](https://www.erdosproblems.com/142)

Run the verifier with a prepared formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 using Lean 4.33.1. It checks the pinned source hashes, builds in a fresh directory, and independently replays the proof modules. The historical interval enumeration needs more memory than the other proofs. The script allows up to 16 GB for its two largest modules. [Dependency and source manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
