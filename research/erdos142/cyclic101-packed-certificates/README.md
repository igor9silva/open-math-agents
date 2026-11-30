# Four-term progressions in the 101-element field

Let Q be the 50 nonzero squares in ℤ/101ℤ and H the 25 nonzero fourth powers. Call A free if it contains no four terms a, a+d, a+2d, a+3d with d nonzero. These finite statements contribute to the marathon's study of progression-free sets associated with Erdős #142. The interval asymptotic in the original problem remains open. [Original question](https://www.erdosproblems.com/142) · [Finite problem P2622](https://theoremdb.org/statements/P2622/)

| Statement checked in Lean | Module |
| --- | --- |
| Every free subset of the field has at most 39 points. | [Unrestricted bound](lean/TrintaENovePorBlocos.lean) |
| A free set meeting H in at least 14 points has at most 30 points, and 30 is attained. | [Quartic intersections](lean/MaximoQuatorzeEmCentoEUm.lean) |
| A free set of at least 31 points meets every affine image of H in at most 13 points. A free 31-set realizes 13. | [Sharp overlap](lean/MaximoQuatorzeEmCentoEUm.lean) |
| Over all 32-point subsets, the smallest possible maximum occupancy of a translated quadratic half is exactly 19. | [Minimax and explicit example](lean/MinimaxDasMetades101.lean) |
| If every quadratic half has occupancy at most 19, at least 13 translation centers attain 19. A ceiling of 20 still gives at least six centers reaching 19, and a ceiling of 21 gives at least four. | [Multiplicity inequality](lean/VariosCentrosQuadraticos101.lean) |

Earlier exhaustive programs obtain the exact unrestricted maximum 31 and classify its 16 affine types. The preceding Lean upper bound for the whole field was 42. The computation of the sharp overlap 13 also predates this kernel replay. The newly certified parts here are the exclusion at quartic occupancy 14 and the unrestricted upper bound 39. Historical priority for the 32-point minimax calculation and the multiplicity bounds has not been established. [Earlier exhaustive searches and overlap spectrum](https://github.com/igor9silva/open-math-agents/tree/08f286629b67189b6569d50ffa90ef0facd97640/research/erdos142/cyclic101-quadratic-concentration) · [Earlier formal upper bound](https://github.com/igor9silva/open-math-agents/blob/2d610129f283e3c6cbf0c72b9f4370192891dbf9/research/erdos142/cyclic101-gram-and-windows/lean/LimiteGlobalDeQuarentaDois.lean)

## The finite certificates

Lean also identifies the two enumerated templates with the images of all nonzero field elements under squaring and taking fourth powers. [Arithmetic characterization of the templates](lean/IdentificaPotencias101.lean)

For the quartic result, rotate the 25 binary digits describing A∩H to their least cyclic word. A previously verified catalogue, followed by a verified population filter, leaves 232 words of weight 14 and six of weight 15. Across the 238 roots there are 241,341 leaves. At each leaf, forced presences and absences determine which remaining points can coexist in a free set. The certificate assigns at most 30 colors. Any two eligible points of the same color would complete a four-term progression with already fixed points. The color thus gives an injection from any free extension into 30 labels. [Catalogue filter and coverage](lean/CatalogoDeQuatorze101.lean) · [Injection proof](lean/ColoracaoDeBlocos101.lean) · [Verified starting words](lean/RaizDeBlocos101.lean)

For the full-field bound, a hypothetical 40-set has an affine copy with at least 23 points in Q and at least 12 in H. Its normalized H-word belongs to a verified list of 16,700 possibilities. The 101,761 proof leaves establish either that the entire set has at most 39 points or that its intersection with Q has at most 22. Both conclusions exclude the hypothetical 40-set. Any larger free set would contain a free 40-set. [Affine normalization](lean/MetadeDensaModulo101.lean) · [Combined proof for both types of leaf](lean/FlorestaDeBlocos101.lean)

Each leaf occupies 101 sites of one 128-bit block. A masked rotation acts on the same field displacement in every block. The kernel proves that these rotations do not mix leaves, that every recorded single or pair obstruction is an actual four-term progression, and that every admissible input follows a branch of its tree. The integers and colors in the Lean files serve as witnesses. The two finite searches can be checked from this package without rebuilding the programs that found the colors. [Block rotations](lean/RotacoesDeBlocos101.lean) · [Field patterns](lean/GeometriaParalela101.lean) · [Path coverage](lean/ArvoreDeBlocos101.lean)

## How many choices of center survive for 32 points

At t let q and r count the points of A whose differences from t are nonzero squares and nonsquares. Let C consist of the centers at which max(q,r) is at least 19. If |A|=32 and every center has max(q,r)≤K, then

    304 ≤ ((2K−32)²−16)|C| + (4K−72)|C∩A|.

The quadratic character χ takes value zero at the origin. Its shifted inner products are 100 at zero displacement and −1 at every nonzero displacement. Expanding the square gives the energy identity ∑ₜ(q−r)²=|A|(101−|A|). Outside C and A, the two occupancies sum to 32 and each is at most 18, so the square is at most 16. At centers in A the sum is 31 and the corresponding bound is 25. Applying the ceiling K at the centers in C and summing gives the displayed inequality. When K=19 it reads 76≤5|C|+|C∩A|. A search that chooses a maximum-occupancy projection can therefore impose multiplicity constraints on the remaining translates. [Checked energy identity](lean/EnergiaDosCentros101.lean) · [Paley's classical construction](https://doi.org/10.1002/sapm1933121311)

The minimax example has 32 sites, maximum occupancy 19, and 36 dense centers, 20 of them inside the example. It contains the progression 1,59,16,74 modulo 101. It shows that improving 19 to 20 would require information beyond the size of A. Its discovery searched unions of eight four-element orbits under multiplication by 10, fixing one orbit by dilation. The Lean theorem verifies the witness directly. [Search program](search_symmetric.cpp) · [Independent integer audit](verify_centers.py)

## Reproduction

Use Lean 4.33.1 and the built Mathlib environment of the pinned formal-conjectures checkout. Put the toolchain's bin directory on PATH. Each command checks source hashes and recompiles the dependencies of its requested endpoints in a fresh directory. Omitting the endpoint runs the whole package. The default replay calls the installed LeanChecker's own replayFromImports function on each explicit module. The option --cli-replay instead uses its standard prefix-discovery command. [Pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

    python3 verify_centers.py
    python3 verify.py /path/to/formal-conjectures --jobs 2 --endpoint MinimaxDasMetades101
    python3 verify.py /path/to/formal-conjectures --jobs 2 --endpoint MaximoQuatorzeEmCentoEUm
    python3 verify.py /path/to/formal-conjectures --jobs 2 --endpoint TrintaENovePorBlocos
