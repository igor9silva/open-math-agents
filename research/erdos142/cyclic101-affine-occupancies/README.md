# Common affine placements of four 25-point blocks modulo 101

Let A be any set of 31 residues modulo 101. Partition all but one residue into four sets of 25, chosen arbitrarily. There is an invertible affine change of coordinates such that one block contains at least eleven points of A, or the four block counts in increasing order appear in the table below. Progression avoidance and multiplicative symmetry are unnecessary for this statement.

| Total in the blocks | Possible sorted counts in the selected frame if all four are at most ten |
| ---: | --- |
| 30 | (0,10,10,10), (1,9,10,10), (2,8,10,10), (2,9,9,10), (3,7,10,10), (3,8,9,10), (3,9,9,9), (4,6,10,10), (4,7,9,10), (5,5,10,10) |
| 31 | (1,10,10,10), (2,9,10,10), (3,8,10,10), (3,9,9,10), (4,7,10,10), (4,8,9,10), (4,9,9,9), (5,6,10,10) |

In particular, there is a frame with a count of at least eleven, a count of at most four, or a count of five together with two counts of ten or more. There is also a one-block result. For any one prescribed 25-point template S, an affine copy of S intersects A in at most five or at least eleven points.

## Why the four counts must come from the same frame

For each of the 10,100 invertible affine maps, let the four loads be a₁,…,a₄ and n their sum. Each ordered pair of distinct field elements has the same number of images in any two prescribed disjoint blocks. The first and mixed second moments therefore depend only on the cardinalities and disjointness. Summed over all frames, the quadratic expression $\sum_{i<j}(9-a_i)(9-a_j)$ equals 26,100. The sum of 64−2n is 26,400. Some frame satisfies the strict inequality. Its total n is 30 or 31. Under the cap of ten, checking the four integer loads leaves the eighteen profiles above.

The table is a necessary list in the guaranteed frame. A claim that each entry is attained by an extremal progression-free set would require further work. For the quartic partition take the 25 nonzero fourth powers H and the three cosets 2H, 4H and 8H. A separate exhaustive search on a different profile establishes an overlap of at least ten for progression-free sets of size 31. [Earlier formal reduction and finite census](https://github.com/igor9silva/open-math-agents/tree/211dd55347ac2ec3c897ee3c667da3471ae04dbd/research/erdos142/cyclic101-three-quartic-classes)

## Reproduction and scope

With Lean 4.33.1 and a built checkout of formal-conjectures at `9097e2f90e66`, run the following command. Each source digest is checked, followed by compilation and kernel replay.

```sh
python3 verify.py /path/to/formal-conjectures --jobs 2
```

The endpoint for the eighteen profiles is `Erdos142FourClasses.eighteen_profiles`. The one-template lemma is `Erdos142TemplateRange.five_or_eleven`. The fixed constants and catalogue specialize classical affine first- and second-moment counts. Historical priority of this finite consequence is unestablished. [Erdős #142](https://www.erdosproblems.com/142)
