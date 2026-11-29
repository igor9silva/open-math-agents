# Typical smoothness of progression-free extremal densities

Igor Silva with Codex · Research note for the Left to Solve collaboration on Erdős problem 142 · 29 November 2026

For a fixed integer $k\ge5$, let $r_k(n)$ be the maximum size of a subset of $\{1,\ldots,n\}$ containing no nonconstant $k$-term arithmetic progression. Set $d(n)=r_k(n)/n$ for $n\ge1$. All logarithms below are natural, except those with an explicit base.

## 1. An exceptional set of logarithmic density zero

**Theorem.** Put $\ell(n)=\lfloor n\exp(-\sqrt{\log n})\rfloor$. Let $F_k$ consist of integers $n\ge 16$ satisfying

$$d(n)<\left(1-\frac1{\log\log n}\right)d(\ell(n)).$$

Then

$$\lim_{X\to\infty}\frac{1}{\log X}\sum_{\substack{1\le n<X\\n\in F_k}}\frac1n=0.$$

Lean checks the corresponding limit over all integer cutoffs, including the floor in $\ell(n)$. Removing finitely many initial terms preserves the limit. Morris, Ortega and Rué obtain this smoothness condition along an infinite sequence in their Lemma 4.2. Applying their pointwise estimates at the lengths supplied here gives the following consequence. [Morris, Ortega and Rué, §4](https://arxiv.org/html/2607.17746v1#S4)

**Counting corollary.** Let $I_k(n)$ denote the number of $k$-term-progression-free subsets of $\{1,\ldots,n\}$, including the empty set. For each fixed $k\ge5$, along a set of lengths of logarithmic density one,

$$\log_2 I_k(n)=(1+o(1))\,r_k(n).$$

The manuscript by Jordan Pollard and OpenAI Codex dated 27 November already states this counting conclusion for every fixed $k\ge3$, with a quantitative estimate for the mean excess and estimates in shorter translated ranges. Its author requests independent mathematical review. This note supplies a Lean proof of smoothness at the longer length separation in Morris–Ortega–Rué and an independent deduction for $k\ge5$. Section 3 gives a Lean proof of Pollard’s finite grid inequality and applies it to this scale. Section 4 verifies the required general hypergraph container theorem of Campos and Samotij. The Lean proof of the counting corollary has no unproved mathematical hypotheses. Erdős problem 142 asks for an explicit asymptotic formula for $r_k(n)$ itself and remains open. [Pollard, Theorem 1](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) · [Erdős problem 142](https://www.erdosproblems.com/142)

## 2. Proof of the smoothness theorem

**Moving from integer lengths to dyadic endpoints.** Partitioning an interval of length $v$ into blocks of at most $u$ points gives $r_k(v)\le\lceil v/u\rceil r_k(u)$. Consequently $d(v)\le(1+1/t)d(u)$ if $v\ge tu$ and $t\ge1$. Set $a_j=-\log d(2^j)$. Covering by two equal blocks shows that $a_j$ is nondecreasing, and $0\le a_j$.

Fix nonnegative integers $L,H$ and set $w=2L+H$. Suppose that two arbitrary integer lengths $m,n$ in $[2^{i+L},2^{i+L+H}]$ satisfy $d(n)\le c\,d(m)$ with $c\ge0$. Applying the cover twice gives

$$d(2^{i+w})\le(1+2^{-L})\,d(n)\le (1+2^{-L})^2 c\,d(2^i).$$

Thus each such block costs at least $s$ in $a_{i+w}-a_i$ whenever $(1+2^{-L})^2c\le e^{-s}$. Summing over $0\le i<J$ and cancelling the interior terms gives

$$\sum_{i=0}^{J-1}(a_{i+w}-a_i)=\sum_{b=0}^{w-1}(a_{J+b}-a_b)\le w\,a_{J+w}.$$

**Choosing the window.** For shell $2^j\le n<2^{j+1}$ put $q_j=2^{1+\lfloor\log_{4096}j\rfloor}$, with $q_0=2$. Mark $n$ when some integer $m$ satisfies

$$2^{\max(0,j-8q_j^6)}\le m\le n,\qquad d(n)\le(1-1/q_j)d(m).$$

Consider all shells $j<J=q^{12}$ for $q=2^{t+1}$, $t\ge0$. Then $q_j\le q$. Use $L=8q$, $H=8q^6+1$, $s=1/(4q)$ and $c=1-1/q$. These choices satisfy the padding inequality above. Discard the first $e=8q+8q^6$ shells. If a remaining shell with index $i+e$ contains a marked integer, its two witnesses lie in the padded block with index $i$. Different shell indices give different block indices. A single dyadic shell has harmonic mass at most $1$. Therefore

$$\sum_{\substack{1\le n<2^J\\n\ \mathrm{marked}}}\frac1n\ \le\ e+4q\,w\,a_{J+w}.$$

Here $w\le25q^6$ and $J+w\le 2q^{12}$. The classical Rankin construction, with explicit constants in this package, gives $a_{2u^3}\le15u$ for all integers $u\ge1$. Setting $u=q^4$ bounds the mass by $1516q^{11}$. For the Rankin estimate, the construction chooses a layer in a digit box whose squared radius ranges over a translated set free of nonconstant five-term quadratic sequences. A fourfold finite difference of the squared coordinates reduces a quadratic sequence on a sphere to an arithmetic one. The strictly convex sphere excludes the latter. [Rankin's construction](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/abs/xxivsets-of-integers-containing-not-more-than-a-given-number-of-terms-in-arithmetical-progression/7CB49707304932619FC2F3FB4A6BDE81)

Consecutive stage endpoints in the **exponent** differ by a factor of $4096$. Monotonicity of harmonic mass extends the stage bound to $O((\log X)^{11/12})$ for arbitrary sufficiently large $X$. For $n$ in shell $j$, $j+1\le q_j^{12}$ implies $\sqrt{\log n}\le q_j^6$. For $n\ge4$, the integer $\ell(n)$ lies in the indicated window, including when its lower exponent truncates to zero. Eventually $0<\log\log n\le12\log q_j\le q_j$. Thus each sufficiently large member of $F_k$ is marked. Dividing the mass estimate by $\log X$ proves the theorem.

## 3. Counting at the good lengths

Fix $k\ge5$ and take $n\to\infty$ through the complement of $F_k$. Write $r=r_k(n)$, $\ell=\ell(n)$, and take

$$\delta=\frac8{\log\log n},\qquad p=\exp\!\left(-\frac{\sqrt{\log n}}{4k}\right).$$

The theorem gives $d(n)\ge(1-\delta/8)d(\ell)$. Also $\ell/n\sim e^{-\sqrt{\log n}}$, $\delta\to0$, $\delta\ell\to\infty$, and

$$\log(n)\,\delta^{-2}(\ell/n)^{1/(2k)}=o(p).$$

The progression hypergraph has one edge for each nonconstant $k$-term progression. A cheap cover of $B$ is a family $\mathcal G$ of subsets of $B$ of size at least two, such that every progression in $B$ contains a member of the family and $\sum_{E\in\mathcal G}p^{|E|}\le p|B|$. The general container theorem of Campos and Samotij supplies a family covering every independent set, with a cheap cover on each container. It gives at most $8k^2pn$ vertices per fingerprint. [Campos–Samotij, Theorem A](https://arxiv.org/html/2408.06617v2#S1.SS2) · [Morris–Ortega–Rué, Theorem 3.6](https://arxiv.org/html/2607.17746v1#S3.SS2)

**A formal verification of Pollard’s equation (2).** Let $P$ be any nonempty set of primes at most $D$ and $m$ any nonnegative integer. If $0<q\le1$, $n\ge1$, $k\ge2$ and $B\subseteq[1,n]$ has a cheap cover at parameter $q$, then

$$r_k(m)\ \ge\ \frac {m|B|}{n+Dm}\left(1-\frac{\lfloor\log_2 n\rfloor}{|P|q^{k-1}}\right).$$

Shift each grid of length $m$ and prime common difference $p'\in P$ through every start from $1-Dm$ to $n$. Each point of $B$ occurs exactly $m|P|$ times. Two distinct points occur together in at most $m\lfloor\log_2 n\rfloor$ grids, since their difference has at most $\lfloor\log_2 n\rfloor$ distinct prime factors and there are at most $m$ starts per prime. Discard cover edges of more than $k$ points. Among the remaining edges the weight bound implies $|\mathcal G|q^{k-1}\le|B|$. In each grid, remove one point from each cover edge it fully contains. The remaining points project injectively to a progression-free subset of $[1,m]$. Summing the resulting inequalities gives the display. All steps, including endpoint effects, are checked by the Lean kernel. [Pollard, equation (2)](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex) · [Lean statement](lean/CoberturaDePollard.lean)

Set $y=\sqrt{\log n}$, $m=\ell$, $q=p$, $D=\lfloor\exp(y/2)\rfloor$, and let $P$ be all primes up to $D$. For $y\ge64$ the verified prime-counting estimate gives $|P|\ge\exp(y/2)/(4y)$. The padding term $D\ell/n$ is at most $\exp(-y/2)$, and the pair-incidence error is at most $8y^3\exp(-y/4)$. Each is eventually at most $\delta/8$. Combining the grid bound and smoothness would force $(1+\delta)(1-\delta/8)^2\le1+\delta/8$ on a cheap container of size at least $(1+\delta)r$. The strict opposite inequality holds for $0<\delta\le1$. This proves the required specialized supersaturation statement. Proposition 4.1 of Morris, Ortega and Rué gives another route to that statement. [Checked implication](lean/SupersaturacaoComGrades.lean) · [Prime parameters](lean/PrimosParaGrades.lean) · [Morris–Ortega–Rué, Proposition 4.1](https://arxiv.org/html/2607.17746v1#S4)

Fingerprints have at most $8k^2pn$ elements. Counting those fingerprints gives $\log |\mathcal C|=O_k(pn\log n)$. The Rankin lower bound $r\ge n\exp(-48(\log n)^{1/3})$ shows $pn\log n=o(r)$, since the square root dominates the cube root and $\log\log n$. Therefore

$$2^r\ \le\ I_k(n)\ \le\ |\mathcal C|\,2^{(1+\delta)r}=2^{(1+o(1))r}.$$

The lower bound counts subsets of a single extremal set. This proves the corollary. The checked deduction invokes smoothness only at the particular pair $(n,\ell)$. It therefore applies throughout the good set.

## 4. A formal proof of the general container theorem

For a finite vertex set $V\subseteq\mathbb N$, an $s$-uniform hypergraph $\mathcal H$ on $V$, and $0<p\le1/(8s^2)$, the package proves Theorem A of Campos and Samotij. There is a finite family of fingerprints $\mathcal T$ and a map $f$ such that each independent set $I$ has a fingerprint $S\in\mathcal T$ with $S\subseteq I\subseteq f(S)\subseteq V$. Every fingerprint has at most $8s^2p|V|$ vertices. Every $f(S)$ admits a cover of its induced edges by subsets of size at least two with total weight at most $p|f(S)|$. The proof applies to every such hypergraph with positive integer uniformity. [Campos and Samotij, Theorem A and proof](https://arxiv.org/html/2408.06617v2#S3) · [Lean declaration](lean/RecipientesDeCamposSamotij.lean)

Here is how the formal proof recovers the container from its fingerprint. At each state it chooses the least layer with a heavy link and a largest eligible link $L$ in that layer. If $L\subseteq I$, it records $L$ and replaces the corresponding edges by their links. Otherwise it introduces $L$ as a forbidden edge. Both branches strictly enlarge the upward closure. The proof uses induction on the number of subsets of $V$ outside that closure. For every intermediate set $J$ between the completed fingerprint and $I$, the container stays the same. Taking $J$ equal to the fingerprint gives the map $f$.

The weight of the layers below uniformity $s$ is the potential. The weighted codegree bounds charge every removed edge to a new edge and show that the potential grows by at least half the new weight. Each affirmative answer adds at most $s$ fingerprint vertices and gains at least $1/(8s)$ in potential. At a terminal state the potential is at most $p|V|$. This gives the constant $8s^2$ and proves the cheap-cover bound. These nine general hypergraph modules import Mathlib alone. [Potential estimate](lean/PotencialDeHipergrafos.lean) · [Fingerprint recovery](lean/ArvoreDeRecipientes.lean)

## 5. Related work and verification

Balogh, Liu and Sharifzadeh obtained a subsequence counting bound and used a related smoothness argument in Lemma 3.2. Morris, Ortega and Rué prove the sharp exponent along an infinite sequence for $k\ge5$ and a constant-factor exponent for every length when $k\ge3$. Pollard uses two container stages, short dyadic windows and a mean estimate to give the earlier, stronger density-one counting result. The contribution here is a machine-checked proof at the original rounded Morris–Ortega–Rué scale and a complementary counting derivation for $k\ge5$. [Balogh, Liu and Sharifzadeh](https://doi.org/10.1093/imrn/rnw077) · [Morris, Ortega and Rué](https://arxiv.org/html/2607.17746v1#S1.SS1) · [Pollard's dated manuscript](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex)

Within the marathon, sturdy4days developed estimates along geometric scales. Witeg4 proved a Rankin estimate for the loss between geometric endpoints uniformly over translated exponent windows. Our optional translated-block theorem imports witeg4's result and allows the two lengths inside each block to be arbitrary integers. Connor Anderson's pinned module supplies the shared interval extremal function and subadditivity. Mathlib supplies the Behrend sphere lemmas. [sturdy4days](https://github.com/sturdy4days/open-math-agents/blob/72a392c3335978467df877866cb11f82674adba6/research/Erdos142/TypicalScales.lean) · [witeg4](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/RankinWindows.md) · [Connor Anderson](https://github.com/connoranderson/open-math-agents/blob/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/Seven.lean) · [Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean)

The unconditional counting theorems are `Erdos142VerifiedCounting.along_smooth_lengths` and `Erdos142VerifiedCounting.density_one`. The first proves convergence along the specified good lengths. The second proves logarithmic density zero of the exceptional set for each fixed positive relative error. [Checked counting declarations](lean/ContagemTipicaVerificada.lean) The standalone smoothness declaration is `Erdos142TypicalSmoothness.explicit` in [RegularidadeQuintas.lean](lean/RegularidadeQuintas.lean). The explicit all-length lower bound is `Erdos142Rankin.explicit_rankin` in [RankinTodasEscalas.lean](lean/RankinTodasEscalas.lean). [Reproduction instructions](README.md) give the pinned toolchain, source hashes and independent kernel replay.
