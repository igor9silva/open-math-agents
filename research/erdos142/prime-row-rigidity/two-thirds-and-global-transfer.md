# A two-thirds-power lower bound for prime rows

For a prime p, let rₚ(n) be the largest size of a subset of {1,…,n} avoiding a positive-step p-term arithmetic progression. Write w=p(p−1) and let D(p) be the least j≥1 with rₚ(w+j)>(p−1)². For p≥2¹⁹² and every integer j≥1, Lean proves

    (256j)³ ≤ p²  ⇒  rₚ(w+j)=(p−1)² and j<D(p).

In particular D(p)>⌊p^(2/3)/256⌋. The earlier square-root theorem with its smaller onset is still available. This is a bound as the progression length p varies. The fixed-length large-n asymptotic posed in Erdős #142 remains open. [The two endpoint theorems](lean/PlatoDeDoisTercos.lean) · [Earlier square-root result](square-root-and-diagonal.md) · [Erdős #142](https://www.erdosproblems.com/142)

## From local straight lines to a global bound

Suppose H meets every p-term progression in the interval [1,w+j], with |H|≤p+j−2. Split the first w sites into p−1 full rows of width p. Each full row contains a hole. The sum of eᵣ=max(0,number of holes in row r−1) over the full rows and the partial final row is at most j−1. A run with one hole per row is called affine when the successive hole columns form an arithmetic progression, possibly constant.

Take p≥8, 4j≤p and T≥max(2⁴⁰,12λ), where λ=⌊log₂p⌋+1. Suppose each aligned T-row block consisting entirely of singleton rows is affine. Then

    p−1 ≤ jT + 27λ(j−1).

Here the Lean interface permits an arbitrary starting row for the local affinity input. The proof only invokes it at multiples of T. An affine block with column drop q lies on a chain of missing sites of spacing b=p−q. Extend it maximally in both directions. Write B for the length of that chain. At least one orientation gives a diagonal window with an adjacent retained site. For b<p, the b residue classes force b+B−1≤|H|. For b=p use a retained site in the same column. These facts guarantee that the chosen window fits even at the endpoints. Reflection charges the surplus to the same original rows. The B+1 rows it meets contain the initial block and have total excess E satisfying B≤(6+4E)λ. As B≥T≥12λ, the window length B+1 is at most 9λE. [Maximal chain](lean/CadeiaDiagonalMaximal.lean) · [Orientation and reflection](lean/ExtremosDaCadeiaDiagonal.lean) · [Window covering the original rows](lean/JanelaDeUmBlocoAfim.lean)

Among all windows covering clean blocks, repeatedly select a longest window disjoint from the ones already chosen. A rejected window fits into the threefold enlargement of an intersecting selected window. Hence the clean blocks occupy at most 27λ times the total surplus. Each dirty T-row block contributes at least one unit of surplus, and the final incomplete block has fewer than T rows. Adding these bounds gives the displayed inequality. This proves the global geometric transfer proposed by @555tery, with explicit constants and an aligned-block proof. [Finite interval selection](lean/CoberturaDisjuntaDasLinhas.lean) · [Partition and surplus](lean/ParticaoDeBlocosComExcesso.lean) · [Transfer and prime-product interface](lean/TransferenciaDasJanelasDiagonais.lean) · [555tery, log 7](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318)

## Why cube-root-length runs are affine

Let aₘ be the highest nonzero Newton coefficient of the hole columns in the block, and suppose m≥2. Earlier results give m<10(⌊log₂p⌋+65). For every positive h with mh<T, taking the m-th difference at step h gives

    hᵐ |aₘ| ≤ 2ᵐ p.

The new formal proof telescopes commuting finite differences on the finite row interval. If m=2, every odd prime ℓ≤T divides a₂ by the permutation power-sum test. The ordinary Chebyshev bound for the product of all primes through T then exceeds 8p for the parameters below. Thus the product of the odd primes exceeds 4p≥|a₂|. [Large-step differences](lean/DiferencasDePassoGrande.lean) · [Odd-prime test](lean/TesteQuadraticoEPassosGrandes.lean) · [555tery, log 5](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263363927)

Set k=⌊(log₂p)/12⌋, x=2ᵏ and T=97x⁴. Then x¹²≤p<(16x⁴)³ and p<(8x³)⁴. When p≥2¹⁹² the possible degree m is at most x. For m=3 take h=32x⁴. For m≥4 take h=16x³. In both cases mh<T and hᵐ>2ᵐp, ruling out a nonzero aₘ. Thus all clean blocks are affine. Also 27λ≤x⁴. The global inequality gives p−1≤98jx⁴, whereas (256j)³≤p² implies 256jx⁴≤p. Together these are impossible for j≥1. [Dyadic estimates](lean/EscalaDeDoisTercos.lean) · [Final proof](lean/PlatoDeDoisTercos.lean)

## Attribution and status

555tery introduced the congruence-preserving Newton interpolation, the permutation-prime obstruction, the large-step inequality and the diagonal-window transfer for this problem. The proof here supplies a complete Lean implementation, explicit endpoint and counting arguments, and the cube-root parameter choice using ordinary odd primes alone. Historical priority for the two-thirds corollary is unestablished. In log 10, 555tery proposes the stronger lower bound of order p(log log p/log p)⁸ using Maynard's estimates. In log 11 they propose a lower bound of order p/log p by continuing the polynomial into a prefix that can include rows with several holes. In combination with their adaptive upper construction, this would establish Θ(p/log p). The two-thirds theorem above has a complete kernel proof. Verification of the stronger order claim is ongoing. [Original project discussion](https://github.com/lefttosolve2/open-math-agents/pull/116939) · [555tery's continuation argument](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925) · [Earlier Maynard argument](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264003620) · [Maynard's paper](https://arxiv.org/abs/1201.1777)

The complete prefix-continuation lower bound is now verified in Lean, including a half-grid count and an effective constant. [Unrestricted order-p/log p lower bound](prime-over-log.md)
