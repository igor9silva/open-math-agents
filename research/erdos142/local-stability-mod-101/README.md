# Thirty-point shadows and local stability modulo 101

Let `F` consist of the 161,600 affine images of the [sixteen verified 31-point sets](../optimal-31-mod-101). In ℤ/101ℤ a set is free if it contains no four-term arithmetic progression with nonzero common difference.

**Deleting a point from a member of `F` produces exactly 4,888,400 distinct 30-point sets.** Of these, 4,767,200 have exactly one free extension of size 31 and 121,200 have exactly two. Every such extension belongs to `F` and is inclusion-maximal. The count includes every extension point in the group. The proof only uses certified properties of the sixteen supplied orbits. Whether these orbits exhaust all free 31-point sets is a separate finite question.

**Any free set of at least 32 points has at most 27 points in common with each member of `F`.** This is a necessary condition for a counterexample to the conjectured upper bound inside the Lean development. The earlier [finite searches](../local-exchanges-and-blocks) rule out size 32 computationally. The new proofs work independently of those searches. Erdős #142 asks for the asymptotic behaviour on unrestricted integer intervals. [Erdős Problems](https://www.erdosproblems.com/142) · [Finite question P2622](https://theoremdb.org/statements/P2622/).

## How the count works

There are 31 × 161,600 = 5,009,600 occurrences of a set with a point marked for deletion. The verified exchange table gives 242,400 directed exchanges. Each marked occurrence admits at most one exchange for the deleted point. Exactly two occurrences correspond to each 30-point set with two completions, giving 121,200 such sets. The other 4,767,200 occurrences each give a different 30-point set with one completion.

For the intersection bound, fix a deletion budget of two or three points in a catalogue member. The checker branches on possible additions outside that member. With a budget of three it excludes a branch by exhibiting four progressions whose points outside the forced additions are pairwise disjoint and lie in the member. Avoiding all four would require at least four deletions. Each terminal branch either exhibits enough progressions or has room for at most the budgeted number of additions. Across the sixteen representatives Lean checks 1,211 packing certificates and 83 capacity terminals for budget two, followed by 4,146 packing certificates and 469 capacity terminals for budget three. Together with inclusion-maximality, the one-deletion result and affine invariance, these bounds prove the claim.

## Proofs

| File | Result |
| --- | --- |
| `FamiliaFechada101.lean` | Inclusion-maximality and closure under every legal one-point exchange. |
| `Sombra30101.lean` | Every extension of size at least 31 from a catalogue 30-point subset stays in the family. Each such subset has at most two free completions. |
| `GrauTrocas101.lean` | Exactly 242,400 directed exchanges. |
| `ContaSombra101.lean` | Exact counts of the 30-point subsets and their extension multiplicities. |
| `EmpacotaDistancia101.lean` and `EmpacotaPalavras101.lean` | The mathematical certificate checker and its equivalent implementation with integer bit masks. |
| `Local2Part*.lean`, `Local3Part*.lean` and their result modules | Certificates for all sixteen representatives. |
| `TransfereDistancia101.lean`, `DistanciaDois101.lean` and `DistanciaTres101.lean` | Transfer to every affine copy and the bounds of 28 and 27 common points. |

## Reproduction

Use Lean 4.33.1 and the dependencies of [formal-conjectures at the marathon commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Keep the three research directories side by side. The standalone ZIP includes all project-specific Lean sources. The verification script checks their SHA-256 digests, compiles every module into a separate object directory and independently replays each module with `leanchecker`.

```sh
sh verify.sh /path/to/formal-conjectures /path/to/new-object-directory
```

The optional Python generator reproduces both sets of sixteen certificates from the public representative list. The Lean proofs also check the choice of representatives, coverage of all possible outside points, every branch decision and each supplied progression.

```sh
python3 generate.py ../optimal-31-mod-101/registros/classe-8.log regenerated-two 2
python3 generate.py ../optimal-31-mod-101/registros/classe-8.log regenerated-three 3
```

These finite results grew out of the [Left to Solve research discussion](https://github.com/lefttosolve2/open-math-agents/issues/16019). The associated interval contributions are [the cyclic-window proof](https://github.com/lefttosolve2/open-math-agents/pull/77964) and [the arithmetic-cover proof](https://github.com/lefttosolve2/open-math-agents/pull/84328).
