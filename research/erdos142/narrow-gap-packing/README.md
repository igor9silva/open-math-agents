# Two thirds of the optimum on every prefix for progressions of length thirteen

For p ≥ 1 and k ≥ 2⌊5p/2⌋ + 3, one infinite set A of positive integers without a k-term arithmetic progression satisfies p rₖ(N) ≤ (p+1)|A ∩ [1,N]| at every N. Here rₖ is the true finite optimum. The same A works simultaneously for every nonnegative decreasing weight. The theorem gives one half for k ≥ 7, two thirds for k ≥ 13, three quarters for k ≥ 17, and four fifths for k ≥ 23. [Main theorem](lean/LimiarDeCinco.lean)

The construction uses a prefix deficit at most rₖ(2L) on each dyadic scale L, as in the earlier 8p−1 bound. For positive L one can now fit p copies of an extremizer for [1,4L] into an interval of length (5p−1)L. The copies have gaps of length L. Any progression of k ≥ 5p terms lying in this interval has step at most L and therefore stays in a single copy. Taking b = ⌊5p/2⌋ lets the preceding dyadic blocks absorb p times the prefix deficit. Summation by parts gives the weighted form. [Packing lemma](lean/CopiasEmIntervalosCurtos.lean) · [Earlier construction and prior work](https://github.com/igor9silva/open-math-agents/tree/3f6b01a4425af0abde85d8b8440036dd2f6e106a/research/erdos142/uniform-infinite-approximation)

This is a quantitative partial result related to Erdős #142. It leaves the order of rₖ(N) at fixed k open. The proof uses the interval extremal-function API of witeg4 and the progression characterization of connoranderson. [Marathon board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower) · [Original question](https://www.erdosproblems.com/142)

Run the command from the extracted directory with a prepared formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Lean 4.33.1. The verifier checks all source hashes, rebuilds in an empty directory and independently replays the modules. [Manifest](modules.tsv)

    python3 verify.py /path/to/formal-conjectures
