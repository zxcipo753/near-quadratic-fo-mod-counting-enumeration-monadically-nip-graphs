# Near-Quadratic FO+MOD Model Checking, Counting, and Constant-Delay Enumeration on Monadically NIP Graphs

Qian Peng and Peiwei Wu · First published December 30, 2026 · Revised January 1, 2027 · Version 1.1.0

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) is the corresponding author.

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff) · [Zenodo record for all versions](https://doi.org/10.5281/zenodo.25807676)

## Result

For every fixed FO+MOD query on a monadically NIP graph class, a deterministic algorithm decides sentences, counts ordered answers exactly, and prepares duplicate-free enumeration in $O((n+2)^2\operatorname{polylog}(n+2))$ time. The input consists of an adjacency matrix, optional unary marks from a fixed palette, and the query. No decomposition or class parameters are required. Packing across rows gives quadratic time on a logarithmic-word RAM, either with unit-cost bitwise operations and shifts or by tabulating short-word operations using addition, subtraction, comparisons and array access. This is tight for individual matrix-entry probes. For each fixed query the worst-case delay is constant, including the first answer and exhaustion.

A modular quantifier counts vertices satisfying its body. It may retain any number of free variables and nest with quantifiers of different moduli. An answer is an ordered tuple, possibly with repeated vertices. A true sentence has one answer, the empty tuple.

On hereditary classes, a computable bound on excluded orders of flipped crossings and comparability grids yields computable parameter factors. Without such a bound, each task admits a fixed-parameter algorithm exactly when that same task does on unrestricted graphs. For enumeration the delay, including the first answer and exhaustion, must be bounded by a computable function of the query length.

## Reading the proof

The [ordinary FO companion](https://doi.org/10.5281/zenodo.25820565) gives the join construction, distance tables, correction of integer tuple counts, iterator structure, and search for a finite failure. The [modular companion](https://doi.org/10.5281/zenodo.25805845) treats sentence decision on nowhere dense graphs and monadically stable structures of fixed arity. On nowhere dense graphs its Proposition 4.1 also gives exact counts and a total time bound for listing answers. Here the delay between successive answers is bounded in the worst case on every monadically NIP graph class.

- Sections 2–3 construct the sequence of joins directly from the matrix.
- Section 4 proves the modular type bound with degree independent of palette and period. The first-blocker lemma accounts for far witnesses both with named constants and with tags for future joins. Guarding the interpreted domain preserves exact witness counts.
- Section 5 uses a six-vertex path to explain how the first blocking coordinate prevents double subtraction. Presence is stored independently of residues. A second path illustrates why both legs of a shortcut must fit within the radius.
- Sections 6–9 bound storage, correct the tuple counts, organize enumeration and choose a successful trial without advice. Section 9.4 gives the packing and tabulation arguments. Section 9.5 shows how to count completions under pins and an interval restriction.
- Section 10 uses the published [STOC 2024 obstruction and interpretation theorems](https://doi.org/10.1145/3618260.3649739). The modular translation preserves witness counts and recovers the original vertex names throughout enumeration.

## Reproducing the finite checks

Run the following command in the repository root with Python 3.8 or later. The checker uses only the standard library and requires assertions to be enabled.

```sh
python3 -I -B -W error verify.py
```

All 19 suites should finish with exit status zero and the final line `PASS finite comparisons only`. The three-step rule is checked on all 54,253 graph–partition pairs of orders one through five with minimum representatives and all 512 binary three-by-three rectangles. The 2,812 nested-sentence tests use the least common multiple of each formula’s moduli and cover all labeled simple graphs through order four. On a 31-vertex path with two simultaneous joins, the checker compares the complete sets of candidate classes and option indices for every singleton prefix with the literal radius-12 balls. The 619 in-range ordered pairs include $(0,12)$ and exclude $(0,13)$.

The direct record calculation recomputes distances and extends tuples one vertex at a time using the same unary tags. The formula oracle evaluates assignments on the original matrix. Separate tests check weighted component counts, local lists for pinned coordinates, interval prefix sums, selection by lexicographic rank, packed column sums, short-word tables, retaining-child counts and recovery of names and marks from relabeled decorations.

The checker uses small dense tables, selected chains and direct set operations. Some tests isolate a single transition or just the lower levels of a record, and options may be rebuilt during iteration. The checker does not construct the full space-bounded index. These finite comparisons do not certify running time, worst-case delay, infinite-family arguments or the external graph theorems.

## Changes in 1.1.0

The paper uses a sharp three-step flip rule and a common rank budget for counting and enumeration. The same weighted recurrence now gives unrestricted counts and counts with prescribed coordinates. The preprocessing proof treats direct scans, packing and tabulation together and gives a space bound for long queries. A shared path recovers vertex names with linear added size.

The manuscript and accompanying materials are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
