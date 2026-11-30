# Four-term progressions modulo 101 by sums of squares

Let A be a subset of ℤ/101ℤ in which no four-term progression has nonzero step. The Lean kernel proves **|A| ≤ 42**. The global sum of squares gives 43 on its own. Ten-site restrictions give the extra unit. Two larger exhaustive searches obtained the exact maximum 31. A 31-point example, its use as digits in interval constructions, and several intermediate upper bounds were checked earlier. The fixed-length asymptotic in Erdős #142 remains open. [Lean theorem](lean/LimiteGlobalDeQuarentaDois.lean) · [Earlier exhaustive searches](https://github.com/igor9silva/open-math-agents/tree/df5f4c11a00459779dc2e36e48d087523d12578d/research/erdos142/independent-31-enumerations) · [TheoremDB finite question](https://theoremdb.org/statements/P2622/) · [Erdős #142](https://www.erdosproblems.com/142)

## Replay

Use Lean 4.33.1 and a built checkout of the pinned formal-conjectures revision. The verifier compiles from source and calls the independent Lean kernel checker on every module. Three workers can process independent modules concurrently. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

    python3 verify.py /path/to/formal-conjectures --jobs 3

These two shorter commands check the original certificates with Python's standard library. The certificate excluding 44 points is 12,960 bytes. The certificate excluding 43 points is 21,126 bytes.

    python3 check_exact.py
    python3 check_window.py certificado-misto-m43-n10.json

To regenerate the tables used by Lean from the original integer certificates, run these commands in this directory.

    python3 generate_tables.py regenerated
    cmp regenerated/DadosInteirosDasIncidencias.lean lean/DadosInteirosDasIncidencias.lean
    cmp regenerated/SaldosNumericosDasIncidencias.lean lean/SaldosNumericosDasIncidencias.lean
    python3 generate_window_tables.py certificado-misto-m43-n10.json regenerated
    cmp regenerated/DadosDaJanelaDez.lean lean/DadosDaJanelaDez.lean
    cmp regenerated/SaldosDaJanelaDez.lean lean/SaldosDaJanelaDez.lean

## The global Gram inequality

For a finite pattern S, let y(S) be the probability that a uniformly random invertible affine map sends S into A. There are 10,100 such maps. Write P(r,b)={b−r,b+r}. Let u be the given integer vector of length 101, C(d)=∑ᵢ uᵢuᵢ₊d, L the integer matrix of size 50, and G its product with its transpose. In the expression below r and s range from 1 to 50 and d ranges over the cyclic group.

    ∑ᵣ,ₛ,𝑑 G(r,s) C(d) y(P(r,0) ∪ P(s,d)) ≥ 0.

For each column j of L, square the weighted sum of the indicators that the affine images of P(r,b) lie in A, using weight L(r,j)u(b). Sum over j and average over affine maps. The product of two indicators is the indicator of their union. Grouping the two centers by their difference gives the displayed inequality. Single-point extension gives ∑ₓ y(S∪{x})=|A|y(S) for every S, including the points x already in S. A four-term progression has incidence zero. [Sum of squares](lean/QuadradosDeIncidenciasAfins.lean) · [Affine normalization](lean/NormalizaQuadradosDasIncidencias.lean) · [Extension and zero incidence](lean/LeituraDasIncidencias.lean)

## The kernel proof of 43

The affine symmetry removes one nonzero radius. The remaining terms use 10,201 pairs (q,b). Each pair carries an explicit scale and translation identifying its pattern with one of 437 representatives. Another 2,020 witnesses cover the extensions of all the base patterns. Lean checks the witnesses, the matrix product, the autocorrelation, every resulting coefficient, and the final strict integer inequality. A signed sum in base 2⁶⁴ verifies equality of all coefficients simultaneously. The sum of their absolute input weights is 579,597,146,690,889,500, strictly smaller than the base. The resulting digit uniqueness statement is proved for arbitrary signed lists. [Digit uniqueness](lean/UnicidadeDoSaldoInteiro.lean) · [Finite checks](lean/TodasAsPaginasDasIncidencias.lean) · [Combining all bounds](lean/InterpretaCertificadoDeGram.lean)

For a hypothetical 44-set, the normalized linear form must be at least 3,294,000,000,000. Its positive coefficients sum to 1,420,647,686,825. The gap is 1,873,352,313,175. Every larger set contains a 44-set. The instantiated theorem uses propext, Classical.choice and Quot.sound. [Final theorem and axiom report](lean/LimiteCiclicoQuarentaTres.lean)

## The ten-site certificate of 42

A second integer Gram factor is combined with a multilinear polynomial H on ten consecutive sites. The polynomial has 374 nonzero coefficients on masks of size at most four. Among the 1,024 ten-bit words, precisely 668 avoid all ordinary four-term progressions. Evaluating H on all 668 gives maximum −3,523. An affine image of a global progression-free set restricts to one of these words. Hence the mean of H is at most −3,523. The mean of each mask monomial is its affine incidence y(S). [Exact integers](certificado-misto-m43-n10.json) · [Independent finite checker](check_window.py)

Subtract H and the weighted extension identities from the global Gram expression. At cardinality 43, the resulting linear form has lower bound 3,294,000,003,523. Its positive coefficients total 1,690,605,051,394, so it can be at most that large. The strict difference is 1,603,394,952,129. Lean proves the averaging identity over all 10,100 invertible affine maps, checks every one of the 1,024 words and all 374 mask labels, and verifies the integer coefficients and the strict contradiction. The signed positional mass is 1,091,003,131,353,160,182, below 2⁶⁴. The final theorem uses propext, Classical.choice and Quot.sound. The standard-library Python checker provides an independent replay of the same certificate. [Affine averaging on a window](lean/JanelaDeIncidenciasAfins.lean) · [From the checked data to the inequality](lean/ConclusaoDaJanelaDez.lean) · [Final theorem and axiom report](lean/LimiteGlobalDeQuarentaDois.lean)

Semidefinite optimization supplied candidate coefficients. Both integer replays use exact arithmetic throughout. Group symmetry and sums of squares have earlier applications to progression counts, including Sjöland's work on three-term progressions. Historical priority for these particular four-term certificates is undetermined. [Sjöland, 2014](https://research.aalto.fi/en/publications/real-algebraic-geometry-in-additive-number-theory/) · [Project discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7253744616)
