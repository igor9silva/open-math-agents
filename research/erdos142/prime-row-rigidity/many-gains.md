# Adding several points to a prime grid

Let L=⌊log₂p⌋+1. There are absolute integers C≥1 and P such that for every prime p≥P, every progression length k≥p and every integer 0≤j<p,

    rₖ((k−1)p+j) ≥ (k−1)(p−1) + ⌊jL/(Cp)⌋.

This gives a single bound across the whole extra row. In particular, using any fixed positive fraction of the row gains at least a constant times log p points, with the multiplicative constant depending on the fraction. For k=p the initial size is exactly (p−1)². The same constants work when k, j and the target gain vary together. [Uniform finite inequality and fixed-fraction corollary](lean/GanhoLogaritmicoNaGrade.lean)

The preceding construction for several centers only guaranteed an arbitrary fixed number of extra points at any fixed fraction of a row. The new proof combines its disjoint column bands with 555tery's adaptive grouping for one point. Each small step now has its own pair of columns. This quadratic cost in the small-step cutoff makes it possible to keep the width of a center's band at O(p/log p) even when the number of centers grows like log p. Historical priority for the resulting uniform inequality is unestablished. [Earlier construction](lean/ReuneAsFaixas.lean) · [Single-point asymptotic](adaptive-upper.md) · [555tery's grouping proposal](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649)

## One band per restored multiple

Restore m of the last multiples of p below (k−1)p. Give each one a disjoint band of 8s columns inside the new part of the interval. In the final 4s columns of each band, match divisibility labels to columns using the finite-field incidence estimate. This provides a backward blocking site for each step d≥2 with multiplier at most p−1−s. The construction uses the same labels in every band. [Matching in an arbitrary band](lean/AtribuicaoEmFaixasAdaptativas.lean) · [Distances for each step](lean/DistanciasAdaptativasNasFaixas.lean)

Take K of order log p, put s=⌊p/K⌋ and D=2mK+1. For a center up to m rows below the last row, the endpoint is at most s(D+1) places ahead. Any crossing progression with step d>D has at most s forward terms after the center and therefore includes its assigned backward site. For d≤D, set aside a separate subinterval of 3D columns. Pick a column b divisible by d and a later column g congruent to p modulo d. Relative to the center x, the two omitted sites are x+b and x−(p−g). The sum of the two distances is at most p, so one site belongs to any crossing progression of that step. All the small steps together use at most 3D² columns. [Placement of the two sites](lean/GuardasSeparadas.lean) · [Combining the centers](lean/GanhoComFaixasAdaptativas.lean)

The band condition 8ms≤j<p ensures m≤K. Consequently D≤2L²+1, while D²K≤p for all sufficiently large p. Thus D²≤s. The label count, incidence error and the pair of columns for each small step all fit at this single scale. This leaves a k-term-progression-free set with at least (k−1)(p−1)+m points. [Cost of small steps](lean/CustoQuadraticoDasGuardas.lean) · [Parameters](lean/ParametrosParaGanhosSimultaneos.lean)

For mixed van der Waerden numbers this gives w₂(k;c)≥(k−1)(p−1)+c+⌊jL/(Cp)⌋ whenever c≥k+j. Taking k=p+1 and gaining three points also bounds the first incompatible prefix for length p+1 by p²+O(p/log p). This prefix is where one progression-free set can no longer attain all finite maxima simultaneously. [Two consequences](lean/GanhosNasLinhasMistas.lean)
