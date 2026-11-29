# Two completed enumerations of the optimal sets modulo 101

For four-term arithmetic progressions of nonzero step in ℤ/101ℤ, two C++ programs exhausted the normalized size-31 search. Both return the same 16 affine classes, accounting for 161,600 labelled sets. Each class contains 10,100 sets. Separate exhaustive computations exclude size 32. [Published representatives, normalization and Lean proofs](https://github.com/igor9silva/open-math-agents/tree/389c491a5690e904fb4dce314ad7fe880762dcb2/research/erdos142/optimal-31-mod-101) · [Upper-bound computation at size 32](https://github.com/igor9silva/open-math-agents/tree/988a3a86c318408ba0b9624dfe5f0a609f0f8d09/research/erdos142/local-exchanges-and-blocks)

## What was cross-checked

The first search splits by the maximum number of symmetric pairs at a common centre into exactly five, six, seven, and at least eight. It exhausts 1,884,588 normalized starting configurations. The second splits into exactly five, exactly six, and at least seven; each is divided into 49 disjoint ranges according to the second normalized pair radius. It independently constructs its starting configurations. Both programs use affine normalization and compatibility-based branch-and-bound. The reorganized last case tests the first program's seven/eight split.

| Second search | Completed slices | Canonical starting configurations | Extension nodes | Raw witnesses |
| --- | ---: | ---: | ---: | ---: |
| Exactly five pairs | 49 | 25,622 | 20,320,865,288 | 0 |
| Exactly six pairs | 49 | 134,799 | 5,878,511,549 | 0 |
| At least seven pairs | 49 | 497,479 | 1,927,858,090 | 1,222 |

Every one of the second search's 1,222 raw witnesses, including repeated occurrences, was compared with the exact multiset predicted by expanding the 16 classes from the first search. All 147 slices matched, including all the empty outputs. The second count of 1,222 and first count of 232 arise from their different rooted enumerations. Orbit expansion and duplicate removal give the same 16 classes. Their minimum widths under affine transformation are 76 for three classes, 79 for four, 80 for six, and 81 for three. Width counts occupied interval positions, so width 76 means that an affine copy fits in {0,…,75}.

## Reproduce

The archive contains the original source of both enumerators, their outputs and two Python audits. Python 3.10 or newer suffices to audit the stored files. Run these commands from the extracted directory.

    python3 ConfereClasses.py first/classe-5.log first/classe-6.log first/classe-7.log first/classe-8.log
    python3 ConfereSegunda.py second first/classe-5.log first/classe-6.log first/classe-7.log first/classe-8.log

For a fresh second enumeration, use a C++17 compiler with 128-bit integers. The runner accepts an optional --jobs argument.

    c++ -O3 -std=c++17 SegundaBusca101.cpp -o second-search
    python3 RepeteClasses.py ./second-search new-second --jobs 4
    python3 ConfereSegunda.py new-second first/classe-5.log first/classe-6.log first/classe-7.log first/classe-8.log

The checksums file covers the complete archive apart from itself. The published Lean files verify normalization, all 16 examples, their inequivalence and orbit sizes. A formal proof that *every* optimal set is on this list still needs a kernel-checked exhaustion. Both completed exhaustive searches here ran as ordinary C++. This finite calculation does not determine the asymptotics of the interval extremal number in Erdős #142. [Original problem](https://www.erdosproblems.com/142)
