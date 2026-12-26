# Sharp conditional normalization for phylogenetic KR distances

**Question:** `evans2012.1`, [Evans and Matsen (2012), Section 2](https://doi.org/10.1111/j.1467-9868.2011.01018.x).
**Status:** a finite-pool answer with a precise interpretation, exact algorithm, and hardness reduction. It is a **partial resolution** of the broadly stated normalization question. Novelty remains subject to expert review.

For two samples of `n` individuals, keep their pooled observations fixed. Divide the observed KR distance by the largest KR distance achievable by reallocating that pool into two samples of size `n`. The answer is the **fraction of the greatest separation compatible with that pool**. It is not a significance level or a universal biological effect size.

## Results

* A positive scale depending only on the reference cannot simultaneously be homogeneous and invariant under arbitrary unused-reference extension. The contradiction already occurs on metric paths; it does not rule out data-dependent normalizers.
* An exact tree-knapsack recurrence computes the pooled maximum. Evaluated bottom-up, it needs `O(V n²)` arithmetic operations and `O(V n)` stored scores. The proof establishes the recurrence over actual allocations, including attainment and infeasible-budget handling.
* The normalized score is in `[0,1]`, attains `1` when the denominator is positive, and is the unique common positive denominator with those sharpness properties.
* The numerator, maximum, and normalized score survive edge subdivision and adding any unused pendant branch. Balanced cut reversal is exact. Common changes in branch-length units cancel.
* Unit-star saturation is exactly PARTITION. A gap amplification retains hardness on binary trees with strictly positive integer edge lengths. The threshold decision is NP-complete for binary-encoded counts; the exact algorithm is pseudopolynomial in compressed counts and polynomial in the explicit pool size.

The complexity classification uses the established NP-completeness of PARTITION. Lean formalizes the actual finite reductions and the cut-score recurrence; it does not formalize Turing-machine encodings or certify the Python runtime.

## Paper, code, and verification status

* [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
* [Exact rational algorithm](checks/algorithm.py), [example input](checks/example.json), and [independent enumeration](checks/verify.py).
* [Definitions](lean/ConditionalKR/Defs.lean) and [proof development](lean/ConditionalKR/Main.lean).
* [Challenge](lean/palomar/ConditionalKR/Challenge.lean), [Solution](lean/palomar/ConditionalKR/Solution.lean), [comparator configuration](lean/palomar/ConditionalKR/comparator.json), and [metadata](lean/palomar/ConditionalKR/formalization.yaml).

**Lean source is reviewed but uncompiled.** There are no `sorry`, `admit`, or added axioms in the development or Solution. The Challenge deliberately leaves proof holes. The requested workflow did not require compilation; no Lean build, axiom audit, or comparator execution has occurred. Therefore this is a submission-structured draft, not a kernel-verified or accepted Palomar submission. Elaboration or theorem-name issues may remain until the first build.

All numbered results of the manuscript map to the Lean declarations listed in the manuscript and metadata. The established tree-KR transport identity is cited background: both the paper and Lean use the same finite cut-score definition. The formal lengths are nonnegative integers; the prototype uses exact rational lengths. Clearing a common denominator preserves all normalized ratios.

```sh
python checks/verify.py
python checks/algorithm.py checks/example.json
python lean/scripts/check_package.py
```

The finite checks pass on 714 tree cases, 5,894 feasible allocations, 363 star reductions, and 351 positive-binary reductions. They compare the dynamic program with independent cut-based exhaustive enumeration using exact fractions, and check cut reversal, zero-mass extensions, subdivisions, sharpness, and the zero-denominator convention.

When compilation is desired:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ConditionalKR/comparator.json
```

The toolchain and Mathlib pin follow the requested reference package, `v4.37.0-rc1`. The comparator command additionally needs the external comparator runner and its sandbox dependencies; this draft follows the reference layout rather than claiming those tools have run.

## Scope and remaining work

The main normalization is for **equal-size finite samples and their fixed pooled integer counts**. The score recurrence is proved for arbitrary tree sizes and budgets. This is not a fixed-number-of-taxa result.

Still open in this package: continuous spread placements; a formal continuous-relaxation/integrality and count-replication theorem; unequal sample-size calibration; triangle-inequality or population claims for the pair-dependent normalization; faster approximation schemes; and empirical usefulness. New data that change the pooled distribution need not preserve the answer.

For example, on a three-leaf unit star with pooled counts `(2,2,2)`, the allocation `(2,0,1)` has raw and maximum KR distance `4/3`, hence normalized value `1`. A diameter or central-point upper bound is `2`, yielding `2/3`. The discrepancy has a concrete cause: this pool cannot be divided into two pure tip groups of equal size.

## Prioritization and prior-art audit

The initially considered `matsen2013-edge-pca.2` was set aside: the original authors already document `guppy lpca`, with explicit subdivision invariance. See [source audit](docs/SOURCE_AUDIT.md). This package does not relabel existing length PCA as a new result. The audit also records later work relevant to older catalogue rows and the limited novelty search for the present normalization.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2 Astra) developed the arguments, Lean source, prototype, checks, and manuscript; a second agent reviewed statement alignment and suggested the positive-binary amplification. No human line-by-line review is claimed. Apache-2.0, as in the repository.
