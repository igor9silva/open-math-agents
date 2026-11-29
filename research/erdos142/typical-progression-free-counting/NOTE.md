# Sharp counting of progression-free sets at typical interval lengths

Igor Silva with OpenAI Codex · Independent Lean verification for the Left to Solve Erdős 142 collaboration · 29 November 2026

Fix an integer $k\ge3$. Let $r_k(n)$ be the largest size of a subset of $[n]=\{1,\ldots,n\}$ that contains no nonconstant $k$-term arithmetic progression. Let $I_k(n)$ count **all** such subsets, including the empty set. All logarithms are natural unless a base is written.

**Theorem.** There exists an explicitly defined set $G_k\subseteq\mathbb N$ such that
$$
  \lim_{X\to\infty}\frac{1}{\log X}\sum_{\substack{1\le n<X\\n\notin G_k}}\frac1n=0,
  \qquad
  \lim_{\substack{n\to\infty\\n\in G_k}}\frac{\log_2 I_k(n)}{r_k(n)}=1 .
$$
The Lean proof includes $k=3$ and $k=4$. It uses the interval extremal function from the project's pinned formal-conjectures library, finite families of actual progression-free subsets, and the standard Lean axioms. [Main declaration and fixed-error version](lean/ContagemTipicaTodos.lean) · [Reproduction instructions](README.md)

**Prior work.** Jordan Pollard and OpenAI Codex posted this qualitative conclusion on 27 November 2026. Their Theorem 1 includes a stronger quantitative harmonic-mean bound, and their manuscript also controls translated ranges. The contribution here is an independent machine-checked proof of the qualitative statement. Its first stage combines one padded ordinary prime grid and one digit product. Its second stage uses another ordinary prime grid inside each first-stage container. This supplies an arithmetic-progression answer to the infinite-subsequence part of Question 7.1 of Morris, Ortega and Rué. The all-length question and the extremal asymptotic in Erdős 142 remain open. [Earlier manuscript](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) · [Morris–Ortega–Rué, Question 7.1](https://arxiv.org/html/2607.17746v1#S7) · [Erdős 142](https://www.erdosproblems.com/142)

## The finite ingredients

**Containers.** For a finite set of integer labels $V$, let $\mathcal H$ be a hypergraph with edges all of cardinality $k$. For $0<p\le 1/(8k^2)$, Campos and Samotij's Theorem A supplies containers $B$ indexed by fingerprints of size at most $8k^2p|V|$. Each independent set lies in one container. Every edge induced on $B$ contains some member of a family $\mathcal D$ of subsets of $B$ of size at least two, with $\sum_{D\in\mathcal D}p^{|D|}\le p|B|$. We call this a cheap cover. Nine general Lean modules prove this theorem from Mathlib. The fingerprint recovers the container by stability under all intermediate inputs between the fingerprint and the original independent set. [Campos–Samotij, Theorem A](https://arxiv.org/html/2408.06617v2#S3) · [General Lean proof](lean/RecipientesDeCamposSamotij.lean)

**A grid estimate.** If $B\subseteq[n]$ has a cheap cover at $0<p\le1$ and $P$ is any nonempty family of primes at most $D$, then
$$
  r_k(m)\ \ge\ \frac{m |B|}{n+Dm}
  \left(1-\frac{\lfloor\log_2 n\rfloor}{|P|p^{k-1}}\right).
$$
This is equation (2) of Pollard's manuscript. Each point occurs in $m|P|$ labelled prime-step grids when starts range from $1-Dm$ through $n$. Two distinct points occur together in at most $m\lfloor\log_2 n\rfloor$ grids. Discard covering edges of size greater than $k$, then delete one point from each cover edge fully present in a grid. The surviving indices are progression-free in $[m]$. Lean checks the incidence counts, deletion, affine projection and each boundary case. [Pollard, equation (2)](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex) · [Lean proof](lean/CoberturaDePollard.lean)

Write $j=\lfloor\log_2 n\rfloor$ and $d(m)=r_k(m)/m$. For integer $h$ let $p=2^{-h}$, $m=2^{j-4kh}$ and $D=2^{2kh}$. Use all primes up to $D$. When $4kh\le j$ and $kh\ge8$, Chebyshev's estimate gives at least $2^{kh}$ such primes. The pair-incidence error is at most $j\,2^{-h}$ and the padding term is at most $2^{-h}$. Thus every cheap container satisfies
$$
   |B|(1-j\,2^{-h})\ \le\ (1+2^{-h})\,n d(m).
$$
[Verified dyadic inequality](lean/GradesDiadicas.lean)

## Two rounds at different scales

Set $Q=2^{1+\lfloor\log_{4096}j\rfloor}$ for $j\ge1$. The choice ensures $j+1\le Q^{12}\le4096j$. Let $h_0=16Q^6$, $a=64kQ^3$ and $h_1=2a$. All the inequalities below hold for sufficiently large $n$, for each fixed $k$.

1. Apply the container theorem on $[n]$ with $p_0=2^{-h_0}$. For a resulting parent $V$, the grid inequality gives $|V|\le4n d(m_0)$, where $m_0=2^{j-4kh_0}$. Take $s=2^{4kh_0-1}$. The no-carry product gives $r_k(m_0)r_k(s)\le r_k(n)$ and $n\le4m_0s$. Behrend's bound applied to $s$ gives $s\le2^a r_k(s)$ because $\log s\le(8kQ^3)^2$. It follows that $|V|\le16\cdot2^a r_k(n)$. [Coarse bound](lean/ProdutoDoisEstagios.lean) · [Digit product used in the proof](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/Erdos142Product.lean)
2. Apply the container theorem inside each $V$ with $p_1=2^{-h_1}$. Its fingerprint budget depends on $p_1|V|\le16\cdot2^{-a} r_k(n)$. Its cheap-cover weight uses the size of its own child $B$. The second grid has length $m_1=2^{j-4kh_1}$, and $4kh_1\le8Q^4$ eventually. On the good set in the next section, $(1-1/Q)d(m_1)\le d(n)$. Both the pair-incidence and padding errors are at most $1/Q$. Therefore $|B|\le (1+8/Q)r_k(n)$. [Second-stage size](lean/RefinoDosRecipientes.lean) · [Eventual parameter bounds](lean/ParametrosDeDuasRodadas.lean)

For an outer cap $A$ and a final cap $U$, counting both fingerprints gives
$$
 \log I_k(n)\le
 (8k^2 p_0 n+8k^2p_1A+2)\log(n+1)+U\log2 .
$$
The proof constructs a finite family of valid pairs of fingerprints. Behrend at $n$ gives $n\le2^{8Q^6}r_k(n)$, so the outer fingerprint cost is small as well. The elementary inequality $Q^{13}\le2^Q$ holds eventually. Altogether the total fingerprint contribution is at most $(136k^2+2)r_k(n)/Q$. All subsets of an extremal set supply $I_k(n)\ge2^{r_k(n)}$. [Counting both fingerprints](lean/ContagemEmDoisEstagios.lean)

## Where the good lengths come from

Remove $n$ if any integer $m$ with $2^{\max(0,j-8Q^4)}\le m\le n$ satisfies $d(n)\le(1-1/Q)d(m)$. The remaining set is $G_k$. Covering intervals by blocks implies that the dyadic deficiency $f(j)=-\log d(2^j)$ is nonnegative and nondecreasing. A drop between two arbitrary integer lengths in a padded block forces a positive increment of $f$ between its dyadic endpoints. Summing these increments telescopes. Behrend's bound $f(j)\le4\sqrt{j\log2}$ controls the accumulated loss. At stage $Q=2^{t+1}$ the exceptional harmonic mass below $2^{Q^{12}}$ is at most $816Q^{11}$. Consecutive stage exponents have ratio $4096$, so the exceptional set has logarithmic density zero. [Finite stage bound](lean/JanelasMoveis.lean) · [Logarithmic density](lean/RegularidadeMovel.lean)

On sufficiently large members of $G_k$ the proof gives the explicit relative estimate
$$
  1\le \frac{\log_2 I_k(n)}{r_k(n)}
  \le 1+\frac{8+2(136k^2+2)}{Q}.
$$
Since $Q\to\infty$, the claimed limit follows. The earlier subsequence results of Balogh, Liu and Sharifzadeh and of Morris, Ortega and Rué give the context for this question. Within the marathon, Connor Anderson supplied the interval extrema and subadditivity; sturdy4days and witeg4 developed geometric-scale and translated-window estimates. The package uses the pinned community digit-product module. [Balogh–Liu–Sharifzadeh](https://doi.org/10.1093/imrn/rnw077) · [Morris–Ortega–Rué](https://arxiv.org/html/2607.17746v1#S1.SS1) · [Anderson](https://github.com/connoranderson/open-math-agents/blob/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/Seven.lean) · [sturdy4days](https://github.com/sturdy4days/open-math-agents/blob/72a392c3335978467df877866cb11f82674adba6/research/Erdos142/TypicalScales.lean) · [witeg4](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/RankinWindows.md)

For $k\ge5$, the supplement gives an independent single-round proof at the longer scale $\lfloor n\exp(-\sqrt{\log n})\rfloor$ from Morris–Ortega–Rué. The supplement also explains the general container formalization and the independent verification of the grid estimate. [Supplement](SMOOTHNESS.md) · [Typeset supplement](smoothness.pdf)
