# Near-Quadratic FO+MOD Model Checking, Counting, and Constant-Delay Enumeration on Monadically NIP Graphs

Qian Peng and Peiwei Wu · December 30, 2026 · Version 1.0.1

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) is the corresponding author.

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff) · [Zenodo record for all versions](https://doi.org/10.5281/zenodo.25807676)

## Result

For every fixed FO+MOD query on a monadically NIP graph class, a deterministic algorithm decides sentences, counts ordered answers exactly, and prepares duplicate-free enumeration in $O((n+2)^2\operatorname{polylog}(n+2))$ time. The input consists of an adjacency matrix, optional unary marks from a fixed palette, and the query. No decomposition or class parameters are required. On a logarithmic-word RAM with unit-cost bitwise operations and shifts, the same tasks take $O((n+2)^2)$ time. This is tight for individually accessed matrix entries. Both implementations have constant worst-case delay for fixed queries, including the first answer and exhaustion.

A modular quantifier counts vertices satisfying its body. It may retain any number of free variables and nest with quantifiers of different moduli. An answer is an ordered tuple, possibly with repeated vertices. A true sentence has one answer, the empty tuple.

On hereditary classes, a computable bound on excluded orders of flipped crossings and comparability grids yields computable parameter factors. Without such a bound, each task admits a fixed-parameter algorithm exactly when that same task does on unrestricted graphs. For enumeration the delay, including the first answer and exhaustion, must be bounded by a computable function of the query length.

## Reading the proof

The [ordinary FO companion](https://doi.org/10.5281/zenodo.25804585) gives the join construction, distance tables, correction of integer tuple counts, iterator structure, and search for a finite failure. The [modular companion](https://doi.org/10.5281/zenodo.25805844) treats sentence decision on nowhere dense graphs and monadically stable structures of fixed arity. On nowhere dense graphs its Proposition 4.1 also gives exact counts and a total time bound for listing answers. Here the delay between successive answers is bounded in the worst case on every monadically NIP graph class.

- Sections 2–3 construct the sequence of joins directly from the matrix.
- Section 4 proves the modular type bound with degree independent of the unary palette and period, and deduces preservation of monadic NIP by one-vertex FO+MOD interpretations.
- Section 5 uses a six-vertex path to explain how the first blocking coordinate prevents double subtraction. Presence is stored independently of residues. A second path illustrates why both legs of a shortcut must fit within the radius.
- Sections 6–9 bound storage, correct the tuple counts, organize enumeration and choose a successful trial without advice. Section 9.4 gives the packed implementation.
- Section 10 uses the published [STOC 2024 obstruction and interpretation theorems](https://doi.org/10.1145/3618260.3649739). The modular translation preserves witness counts and recovers the original vertex names throughout enumeration.

## Reproducing the finite checks

Run the following command in the repository root with Python 3.8 or later. The checker uses only the standard library and requires assertions to be enabled.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

All 15 suites should finish with exit status zero and the final line `PASS finite comparisons only`. The comparisons include every labeled simple graph through order four for selected nested sentences. On a 31-vertex path with two simultaneous joins, the checker compares the complete sets of candidate classes and option indices for every singleton prefix with the literal radius-12 balls. The 619 in-range ordered pairs include $(0,12)$ and exclude $(0,13)$.

The direct record calculation recomputes distances and extends tuples one vertex at a time using the same unary tags. The formula oracle evaluates assignments on the original matrix. Separate tests check packed column sums, counts in the retaining child, and recovery of names and marks in relabeled copies of the auxiliary path construction.

The checker uses small dense tables, selected chains and direct set operations. Some instances use different group sizes, and options may be rebuilt during iteration. These finite comparisons do not certify running time, worst-case delay, infinite-family arguments or the external graph theorems.

## Changes in 1.0.1

The paper distinguishes earlier modular enumeration results from the ordinary FO companion and explains what is needed to transfer the entire iterator. It gives an explicit space bound for long queries, uses a single rank budget for counting and enumeration, and proves the quadratic implementation under the stated word operations. A shared path preserves vertex names with linear added size. The checker now enforces the full shortcut radius before storing an option.

The manuscript and accompanying materials are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
