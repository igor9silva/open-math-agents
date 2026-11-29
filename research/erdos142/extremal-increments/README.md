# How much can the Erdős extremal function grow on a short extension?

Let rₖ(n) be the maximum size of a subset of {1,…,n} without a nonconstant k-term arithmetic progression. Fix k ≥ 3 and a positive integer Q. Consider adding h ≥ 1 positions to any interval of length n ≥ Qh. Let Ωₖ(Q) denote the supremum of the resulting **relative gains**, (rₖ(n+h)−rₖ(n))/rₖ(n).

## A finite two-sided estimate

    1/rₖ(Q) ≤ Ωₖ(Q) ≤ 1/rₖ(⌈Q/2⌉) ≤ 2/rₖ(Q).

The first inequality has an actual witness at h = 1 and Q ≤ n < 3Q. The upper bound holds simultaneously for all n and h with n ≥ Qh. At k = 3 and Q = 6, the normalized quantity r₃(Q) Ω₃(Q) is at least 4/3. Thus 1 cannot replace 2 as a universal upper factor. The best universal factor is between 4/3 and 2. [Two-sided estimate](lean/ModuloDeContinuidade.lean) · [Exact obstruction](lean/TestemunhaDoModulo.lean)

The upper bound follows by taking s = ⌈Q/2⌉ in witeg4's carry-free product. It yields rₖ(n) ≥ rₖ(s)rₖ(h) because (2s−1)h ≤ n. Interval subadditivity bounds the gain by rₖ(h). Subadditivity also gives rₖ(Q) ≤ 2rₖ(s). For the witness, the same product with s = 2 gives rₖ(3Q) ≥ 2rₖ(Q). Look at the first integer after Q where the extremal size increases. Each single-position increment is at most one, so the relative gain there is exactly 1/rₖ(Q). [Prior product and perturbation lemma by witeg4](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/Erdos142Product.lean)

The finite example uses n = 12 and h = 2. The sets {1,2,4,5} and {1,2,4,5,10,11,13,14} witness four marks in [6] and eight in [14]. The Lean kernel checks that every 7-subset of [12] has a triple, and that {1,2,4,5,10,11} is free of triples. Hence r₃(12) = 6 and the relative gain is at least 1/3. These are classical Roth numbers. [OEIS A003002](https://oeis.org/A003002)

## Every exponent below one, and the endpoint

Behrend's bound in Mathlib gives, uniformly in k ≥ 3,

    1/Q ≤ Ωₖ(Q) ≤ 2 exp(4 √(log Q))/Q.

For every ε > 0 the same modulus is bounded by 2 exp(4/ε) Q^(ε−1). At k = 3 the Lean proof also gives Q Ω₃(Q) → ∞ using Mathlib's Roth theorem. More generally, the proof shows the same divergence for each k for which ρₖ(Q)=rₖ(Q)/Q tends to zero. Szemerédi's classical theorem supplies that hypothesis for every fixed k ≥ 3. The package formalizes this final implication for general k and its input unconditionally for k = 3. [Formal bounds and Roth endpoint](lean/ExpoenteDoModulo.lean) · [Szemerédi, Acta Arithmetica (1975)](https://doi.org/10.4064/aa-27-1-199-245)

The prior uniform_increment and perturbation lemmas of witeg4 already establish stability when the extension is o(n), even when k varies. The contribution here is a finite two-sided characterization of the best modulus, its unit-jump witness and a certified obstruction to constant one. No historical priority is asserted. The estimate uses the original extremal function on a smaller interval and leaves its asymptotic formula open. [Erdős #142](https://www.erdosproblems.com/142)

## Reproduction

From this directory run the following command with a prepared formal-conjectures checkout pinned at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and the matching Lean 4.33.1.

    python3 verify.py /path/to/formal-conjectures

The verifier hashes all inputs, compiles each source and independently replays its proof object. Pinned community sources are listed in the manifest. Pass --community-sources DIRECTORY to use local copies. The endpoint theorems use the three standard axioms propext, Classical.choice and Quot.sound. [Manifest](modules.tsv)
