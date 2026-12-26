# Hardness and approximation bounds for maximum-weight trace

[Kececioglu’s question](../../../questions/kececioglu1993.4.json) has a negative answer unless P = NP.

For each fixed rational $0<\eta<1/2$, distinguishing $\mathrm{OPT}\ge(1-\eta)W$ from $\mathrm{OPT}\le\eta W$ is NP-hard for positive integer weights of total weight $W$, even if each pair of rows carries an order-preserving matching. This excludes any fixed positive approximation ratio unless P = NP. A polynomial algorithm achieves $W/[4(L-1)]$ when the maximum active row length is $L\ge2$.

## Reduction

An integer difference is represented by a block of parallel matches. A satisfying assignment translates the rows to realize every corresponding block. Conversely, changing a maximizing bounded assignment at the rows present in a column charges its matches to the satisfied equations touching those rows. Each equation is charged at most four times the block length. Retaining a heaviest difference per pair preserves a high satisfied weight in the yes case and yields pairwise alignments.

The [paper](docs/paper.pdf) uses the [bounded difference theorem](https://www.cs.cmu.edu/~yuanzhou/papers/linz.pdf) and the [Unique Games Theorem](https://github.com/openai/math/blob/main/preprints/The-Unique-Games-Theorem-September-23-2026/paper.pdf). [Moshkovitz](https://eccc.weizmann.ac.il/report/2026/353/) gives an exposition. The [Lean reduction](lean/TraceDistortion/Reduction.lean) starts from the equation gap.

## Computing a trace

The input is a list of ordered rows and rationally weighted matches between positions in different rows. A trace is a set of matches that can all occupy common columns while every row stays in its original order. Let W be the sum of all positive match weights, and L the maximum number of positions in a row incident to those matches. A minimum cut computes D, the minimum total weighted absolute column displacement. Row shifts from displacement and rank labels and a maximum spanning forest give a feasible trace. For L ≥ 2 its score is at least W/[4(L−1)]. For L = 1 it takes all positive matches. With K = max(1, ceil(2D/W)) and W > 0 the score is at least W/(2K). The implementation tries all relevant widths and returns the best trace with explicit lower and upper certificates.

The sum P of the individual row-pair optima and the bound W−D/(N−1), where N counts active positions, are both upper bounds. The forest method also attains at least 2P/k on k active rows, and at least P/a when a forests cover the interaction graph. The spanning-tree guarantee is due to Kececioglu and Myers. Even a single valid match per row pair can force OPT/W below 1/L + ε. [Kececioglu and Myers, §5.2](https://doi.org/10.1007/BF01188580)

Use Python 3 with the standard library. Run the example from this directory.

```sh
PYTHONPATH=checks python3 - <<'PY'
from trace import trace

matches = [(1, 0, 0, 0, 1), (2, 1, 0, 1, 1),
           (3, 0, 1, 1, 3), (3, 1, 1, 1, 7)]
result = trace([2, 2, 2, 2], matches)
print(result["selected"], result["score"], result["upper"])
PY
python3 checks/verify.py
```

## Verification

Lean proves the reduction between bounded integer equations and the ordered-label trace objective. It proves the block score bounds, pairwise compatibility under common offsets, the local loss of retaining a heaviest offset and separation by an approximation oracle. The cut, rounding, forest and random-instance results are formalized. The external hardness theorems, input encoding, global preprocessing, component-order interpretation and polynomial running times are arguments in the paper.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

From `lean/` run the following commands.

```sh
python3 scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

The [configuration](lean/palomar/TraceDistortion/comparator.json) lists the independent targets. [Cut](lean/TraceDistortion/Cut.lean) gives the threshold implications, [Bounds](lean/TraceDistortion/Bounds.lean) gives the shift guarantees, [Forest](lean/TraceDistortion/Forest.lean) constructs a joint order and [Barrier](lean/TraceDistortion/Barrier.lean) proves the random-instance bound.
