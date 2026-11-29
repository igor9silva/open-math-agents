# Replaying sharp counting at typical interval lengths

The main theorem is `Erdos142TwoRounds.logarithmic_density_one` in [ContagemTipicaTodos.lean](lean/ContagemTipicaTodos.lean). It gives the sharp counting exponent on a set of lengths of logarithmic density one for every fixed progression length k ≥ 3, including 3 and 4. The formal proof includes the hypergraph container theorem, the prime-grid estimate, the Behrend bound and all choices of scales. [Research note](NOTE.md) · [Typeset note](note.pdf) · [Single-round supplement](SMOOTHNESS.md).

## Run

Use Python 3.9 or later, Lean 4.33.1 and a prepared [formal-conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib and FormalConjecturesForMathlib dependencies built. Put the matching `lake` on the path.

```sh
python3 verify.py /path/to/formal-conjectures
```

The verifier downloads six pinned source files into a fresh temporary directory. It compares all 49 source files against their SHA-256 digests, compiles them in dependency order and runs Lean's independent `leanchecker` on each resulting module. The package relies on the prepared project's standard library and dependencies. [modules.tsv](modules.tsv) gives the ordered module names, source digests and external URLs.

For an offline run, place the exact external files listed in the manifest in a directory as `Seven.lean`, `RankinFive.lean`, `RankinPolynomial.lean`, `RankinBounds.lean`, `Erdos142Product.lean` and `RankinWindows.lean`. Pass `--community-sources /path/to/that/directory` after the checkout argument.

## Declarations

| File | Declaration | Conclusion |
|---|---|---|
| `ContagemTipicaTodos` | `Erdos142TwoRounds.logarithmic_density_one` | An explicit good set and convergence of the normalized logarithm of the actual count for every fixed k ≥ 3. |
| `ContagemEmDoisEstagios` | `Erdos142TwoRounds.twice_count` | Counts fingerprints on an interval and inside each first-stage container. |
| `RegularidadeQuintas` | `Erdos142TypicalSmoothness.explicit` | The exceptional lengths at the rounded Morris–Ortega–Rué scale have logarithmic density zero for every fixed k ≥ 5. |
| `JanelasMoveis` | `Erdos142MovingWindows.stage_mass` | A finite harmonic-mass estimate from a bound on the dyadic extremal density. |
| `DensidadeRankin` | `Erdos142Rankin.dyadic_rankin` | The dyadic deficiency at exponent 2u³ is at most 15u. |
| `RankinTodasEscalas` | `Erdos142Rankin.explicit_rankin` | An explicit classical cubic-root lower bound at every integer length n ≥ 2. |
| `BlocosTransladados` | `Erdos142TranslatedBlocks.any_start` | A translated-window inequality for arbitrary integer pairs inside each block, using witeg4's geometric result. |
| `RecipientesDeCamposSamotij` | `CamposSamotij.theorem_A` | The general finite hypergraph container theorem with fingerprint size at most 8s²p times the vertex count. |
| `ContagemTipicaVerificada` | `Erdos142VerifiedCounting.density_one` | Unconditional logarithmic density zero for lengths with any fixed relative counting error, for every fixed k ≥ 5. |
| `CoberturaDePollard` | `Erdos142PollardGrid.grid_estimate` | Pollard’s finite grid inequality, with arbitrary bounded prime steps and fully integer endpoints. |
| `SupersaturacaoComGrades` | `Erdos142GridSupersaturation.supersaturation` | No cheap progression cover exists on an oversized set at sufficiently large smooth lengths. |
| `SupersaturacaoComGrades` | `Erdos142GridSupersaturation.count_from_containers` | Density-one sharp counting for fixed k ≥ 5 from the single finite container hypothesis. |
| `MassaTransladada` | `Erdos142LocalMass.local_budget` | A translated bound on the harmonic mass of lengths with arbitrary integer witnesses. |

The top-level declarations depend on `propext`, `Classical.choice` and `Quot.sound`. The package proves [Campos and Samotij, Theorem A](https://arxiv.org/html/2408.06617v2#S1.SS2), Pollard’s grid estimate, the supersaturation deduction, the entropy bounds and the final counting limit. The nine general container modules use Mathlib alone. The full counting proof uses the interval extremal function from the given formal-conjectures checkout. The optional translated-window module is independent of the proof of the main limit.
