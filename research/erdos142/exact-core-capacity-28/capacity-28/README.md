# A twelve-point core and all 5,050 of its affine copies have exact capacity 28

In the cyclic group of order 101, fix C = {±1, ±5, ±13, ±21, ±23, ±25}. Among all sets containing C and avoiding nonconstant four-term arithmetic progressions modulo 101, the maximum size is **28**. One extremal example is

1, 4, 5, 13, 21, 23, 25, 26, 28, 32, 40, 42, 48, 50, 62, 65, 66, 73, 76, 78, 80, 88, 89, 91, 93, 96, 97, 100.

The group maps x → ux+v with u nonzero give 5,050 distinct copies of C. Each has exactly the same extension capacity. The verified starting family is the one in the [preceding affine-copy lemma](lean/CopiasNucleo101.lean). This is a result on this orbit of forced configurations. The global cyclic upper bound requires the other normalized configurations. The interval extremal problem of [Erdős 142](https://www.erdosproblems.com/142) remains open.

## Proof and replay

The certificate branches on whether a residue is present. At each leaf the remaining residues are partitioned into classes in which at most one can be selected. The checker verifies every exclusion against an actual four-term progression and gives an upper bound for the size of every extension of the core. Combining 10,339 nodes, including 5,170 leaves, gives the cap of 28. The final module checks the explicit witness and proves exact attainment.

- [Nucleo28Result.exact_capacity](lean/Nucleo28Result.lean) states the exact maximum for C.
- [Erdos142AffineCapacity.all_5050](lean/CapacidadeAfim28.lean) proves exact attainment and the upper bound for every member of the 5,050-element family.
- [VerificaGrupos101](lean/VerificaGrupos101.lean) proves the soundness of the finite leaf checker.

Use Lean 4.33.1 with a prepared [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). With the matching Lake executable on your path, run the following command from this directory. It verifies the digests of all 111 bundled sources, builds them in order in a fresh temporary directory and invokes leanchecker on each module. The 103 certificate parts are computationally substantial. The final proof depends on the usual propext, Classical.choice and Quot.sound.

    python3 verify.py /path/to/formal-conjectures
