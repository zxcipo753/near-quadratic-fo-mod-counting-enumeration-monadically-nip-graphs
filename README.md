# Near-Quadratic FO+MOD Model Checking, Counting, and Constant-Delay Enumeration on Monadically NIP Graphs

Qian Peng and Peiwei Wu · December 30, 2026  
[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) is the corresponding author.

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## Result

For every fixed FO+MOD query on every monadically NIP graph class, one deterministic algorithm decides sentences, counts ordered answers exactly and prepares duplicate-free enumeration in $O((n+2)^2\operatorname{polylog}(n+2))$ time. Worst-case delay is constant in the data size, including the first answer and exhaustion. The input is an adjacency matrix with optional unary marks and a formula. The algorithm needs no decomposition or class parameters.

A modular quantifier counts vertices satisfying its body. Arbitrarily many free variables can remain in scope, and quantified subformulas can nest with different positive moduli. Exact answer counts include assignments with repeated vertices. A true sentence has one answer, the empty tuple.

On hereditary classes, a computable bound on the orders of excluded flipped crossings and comparability grids suffices for computable parameter factors. In its absence, each task has such a bound exactly when that same task has one on unrestricted graphs. The enumeration criterion requires a computable delay bound in the query length, including the first answer and exhaustion.

## Reading the proof

- Sections 2–3 construct a sequence of complete joins from the matrix.
- Section 4 proves the polynomial type bound and closure under one-vertex FO+MOD interpretations. The degree is independent of the number of unary marks and the common period.
- Section 5 shows why the witnesses on a six-vertex path must be charged to their first blocking coordinate. The algorithm records presence separately from residues, since an even nonempty set and an empty set both have residue zero modulo two.
- Sections 6–9 bound the record sizes, correct the integer counts, construct the iterator and select the number of stages without advice.
- Section 10 uses the published [STOC 2024 obstruction and interpretation theorems](https://doi.org/10.1145/3618260.3649739) for the hereditary classification. The paper proves the structural and algorithmic estimates used in the upper bound directly.

The companion papers treat [ordinary FO counting and enumeration on monadically NIP graphs](https://github.com/zxcipo753/near-quadratic-fo-counting-enumeration-monadically-nip-graphs/commit/57d19694e118c964ecd22b9e4f132e1376bd5b97), [advice-free FO+MOD model checking on nowhere dense graphs and monadically stable structures of arbitrary fixed arity](https://github.com/zxcipo753/advice-free-fo-mod-model-checking-nowhere-dense-monadically-stable/commit/1de8c65a4d8f752d8c113d22328f27dca500357b), and [explicit sparsification of monadically stable relational structures](https://doi.org/10.5281/zenodo.25802632).

## Reproducing the finite checks

Run the following command in the repository root with Python 3.8 or later. The checker uses only the standard library and requires assertions to be enabled.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

All 14 suites should finish with exit status zero. The final line reads `PASS finite comparisons only`. Selected counters from the run with Python 3.8.10 are shown below. They count comparisons or branch occurrences and can include repeated instances.

| Test | Scope |
| --- | --- |
| Query evaluation | 424 modular and 312 ordinary queries compared with literal assignment semantics for counts, multiplicities and emitted sets |
| Sentences | 2,812 nested modular comparisons over all 76 labeled simple graphs of orders zero through four |
| Records | 4,926 arbitrary-tuple lifts, 4,926 projections and 2,692 separated products |
| Overlapping neighborhoods | 153 directly reconstructed anchor histograms on a path and 14 cases where adding the blocked balls gives the wrong residue |
| Iteration | 8,013 non-base and 1,357 base comparisons, including four empty-index calls and four matching diagonal calls |
| Domain translation | 75 relabeled decorations and 450 modular domain-guard tests |

The direct record calculation recomputes distances and extends tuples vertex by vertex using the same unary tags. The formula oracle uses the original matrix. Other tests cover traces, online sampling, refinements, separating flips and the distance lookup tables. Examples include modulus one, non-coprime moduli, repeated coordinates and nested tests.

The checker uses dense small tables, selected chains and direct set operations. Some cases use smaller groups within the tuple budget or omit one spare rank in the extraction step. Options can be reconstructed during iteration. These finite comparisons do not certify asymptotic running time, worst-case delay, infinite-family arguments or the external graph theorems.

## Integrity and compilation

The manifest covers the six other files. Verify it before rebuilding the paper. Tectonic can write a new PDF to a separate directory so the distributed copy remains intact.

```sh
shasum -a 256 -c SHA256SUMS.txt
mkdir -p build
tectonic -X compile main.tex --outdir build
```

The manuscript and accompanying materials are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
