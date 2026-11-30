# Uniform and quantitative gaps between consecutive progression lengths

Write rₖ(n) for the maximum size of a k-term-progression-free subset of {1,…,n}. Fix a gap threshold M. In every interval of X consecutive nonnegative endpoints, starting anywhere, the fraction with r₄(n)<r₃(n)+M tends to zero as X grows. The convergence is uniform in the initial endpoint. The same statement holds for w₂(4;c+a)−w₂(3;c), uniformly in the starting color count and in any a≥0. Thus the exceptions have upper Banach density zero. The result for k=3 is unconditional in Lean. For other fixed k≥3 the formal limit uses the density-zero input rₖ(n)=o(n). [Uniform statement and unconditional case](lean/DensidadeUniformeDasDiferencas.lean) · [Definitions and earlier natural-density bound](adjacent-gaps.md)

## A finite quantitative version

Take any k≥3 and integers X,q with q≥9. Put R=rₖ(kX). Whenever

    2^(9q+3) (1+R) ≤ X,

in every interval of X endpoints at most X/2^q have a gap smaller than

    M(q) = 2^(q²−8q−1).

The same numerical bound holds in every interval of X color counts and for every a≥0. Lean and leanchecker verify this statement for all finite inputs from the stated inequality, with the standard axioms. With Q=X/(1+R) we may take q=⌊(log₂ Q−3)/9⌋ once Q is large enough. The exceptional fraction is then O(Q^(−1/9)), while the guaranteed gap is exp((ln Q)²/(81 ln 2)−O(ln Q)). [Finite quantitative theorem](lean/EscalaTipicaDasDiferencas.lean)

For k=3 the published Bloom–Sisask estimate gives constants c,c′>0 such that, for sufficiently large X, a gap of at least exp(c(log X)^(2/9)) occurs at all but an O(exp(−c′(log X)^(1/9))) fraction of every interval of length X. Indeed R=r₃(3X)≤3X exp(−c₀(log(3X))^(1/9)), so ln Q is bounded below by a positive multiple of (log X)^(1/9). The finite transfer and Behrend input are checked in Lean here. This last numerical asymptotic uses Bloom and Sisask's published estimate as a separate input. Priority for the resulting gap estimates remains unestablished. [Bloom and Sisask, Theorem 1](https://arxiv.org/abs/2309.02353)

## Double counting with multiplicity

For b+m≤rₖ₊₁(t), each gap below m at n≥2t forces rₖ(n)−rₖ(n−2t)≥b by the appending lemma. For any B,X and any h, summing the increments rₖ(B+x+h)−rₖ(B+x) over 0≤x<X costs at most h rₖ(X). To see this, write each increment as h successive one-step differences. At each fixed shift the sum over x telescopes, and subadditivity bounds the result by rₖ(X). If E counts short gaps in an arbitrary X-window, this gives

    bE ≤ 2t (b+rₖ(X)).

For colors the same proof gives bE≤2t(b+rₖ(w₂(k;X))). The image of a color interval under its strictly increasing first forcing length has width at most w₂(k;X), by subadditivity of the forcing length. [Interval comparison](lean/JanelasEntreComprimentos.lean) · [Weighted inequalities](lean/MultiplicidadeDosSaltos.lean)

Finally set t=2^(q²) and b=m=M(q). The formalized Behrend bound gives 2m≤rₖ₊₁(t) and 2m≤rₖ(t). The stated density budget forces t≤X. Otherwise Behrend at X would give X≤2^(8q)rₖ(X), contradicting the budget. Thus m≤R and rₖ(w₂(k;X))≤R. Substitution into the weighted inequality and cancellation of m gives 2^q E≤X. [Behrend input at dyadic scales](lean/ProdutoDoisEstagios.lean) · [Quantitative corollary](lean/EscalaTipicaDasDiferencas.lean)
