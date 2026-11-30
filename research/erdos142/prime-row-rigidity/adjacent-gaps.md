# Gaps between consecutive progression lengths

Maran, Reddy, Sharma and Tripathi (2018, p. 900) bound two differences between rows in their Conjecture 4.3. Write w₂(k;c) for the first interval length at which a coloring with c−1 singleton colors must repeat a singleton color or have a progression of length k in the remaining color. For c≥k≥3, the printed upper bound in each of the following differences is k.

    w₂(k+1;c)−w₂(k;c),          w₂(k+1;c+1)−w₂(k;c).

Both upper inequalities fail already at k=3 and c=4. The three values are w₂(3;4)=8, w₂(4;4)=12, and w₂(4;5)=14. The differences are 4 and 6. These values already appear in Table 3 on the very same page. We checked them independently from the definitions in Lean, by giving progression-free witnesses just below each threshold and exhausting the possible hitting sets at the threshold. The authors' Corollary 2.6 and Theorem 2.9 also give a whole family. At odd primes p they yield w₂(p+1;p+1)−w₂(p;p+1)=p+1 and w₂(p+1;p+1)−w₂(p;p)=p+2. The finite discrepancy follows from published data. [Paper, p. 900, Table 3 and Conjecture 4.3](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16) · [Independent finite certificates](lean/ContraexemplosDeMaran43.lean)

## A density-one strengthening

For k=3, fix any integer M≥1. Among the first X color counts, the fraction for which either displayed gap is less than M tends to zero. The result holds with any fixed number a≥0 of extra colors in the longer row. In particular, increasing the proposed constant to any other fixed value still fails for a set of color counts of natural density one. We also obtain the corresponding statement for the ordinary extremal sizes r₄(N)−r₃(N).

For every fixed k≥3, the same conclusions follow mathematically from Szemerédi's theorem, rₖ(N)=o(N). The Lean version for general k takes precisely this density-zero statement as a hypothesis. The k=3 endpoint is unconditional in Lean through the formalized Roth theorem. The proof below and its implementation are our contribution. We have not established historical priority for this consequence. [Density theorems](lean/DiferencasMistasEmDensidadeUm.lean) · [Formalization of Roth's theorem](https://doi.org/10.4230/LIPIcs.ITP.2022.9) · [Szemerédi's 1975 paper](https://doi.org/10.4064/aa-27-1-199-245)

**Appending a short set.** Put a k-term-progression-free set in [1,N] and a translated (k+1)-term-progression-free set in [N+t+1,N+2t]. A progression crossing the intervening gap has step at least t+1 and takes at most one term from the short interval. Its first k terms would therefore lie in the first set. This proves the finite inequality

    rₖ₊₁(N+2t) ≥ rₖ(N)+rₖ₊₁(t).

**Counting the exceptions.** Choose t with rₖ₊₁(t)≥M. If n≥2t and rₖ₊₁(n)<rₖ(n)+M, then rₖ must increase somewhere between n−2t and n. Each increase can account for at most 2t exceptional endpoints. There are at most rₖ(X) increases through X. Thus the number of exceptions with n<X is at most 2t(1+rₖ(X)). [Appending lemma](lean/ComprimentosConsecutivos.lean) · [Finite count](lean/FrequenciaDosSaltosEntreComprimentos.lean)

**Passing to colors.** At n=w₂(k;c) one has n−rₖ(n)=c. The threshold increases strictly with c and satisfies w₂(k;c)≤kc. Monotonicity gives w₂(k+1;c)−w₂(k;c)≥rₖ₊₁(n)−rₖ(n). Consequently the number of color counts c<X with w₂(k+1;c+a)<w₂(k;c)+M is at most 2t(1+rₖ(kX)). Dividing by X proves the density assertion. One can take t=3ᴹ by the elementary ternary construction. [Exact inverse relation](lean/InverteAsLinhasMistas.lean) · [Finite color estimate and limit](lean/DiferencasMistasEmDensidadeUm.lean)

This concerns consecutive progression lengths and the mixed-color conjecture in the 2018 paper. The asymptotic formula for fixed-length sets in Erdős #142 is still open. [Original research problem](https://lefttosolve.com/p/Erdos142.erdos_142)

The exceptional fractions also tend to zero uniformly over all translated windows. A quantitative bound permits the target gap to grow with X. [Uniform estimates and their proof](uniform-gaps.md)
