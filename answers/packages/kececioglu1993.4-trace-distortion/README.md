# Maximum-weight trace with bounded row length or displacement

**Partial · kececioglu1993.4.** Kececioglu asked for a polynomial-time constant-factor approximation to maximum-weight trace. The algorithm here has such a guarantee for arbitrarily many rows if their active lengths are bounded, or if their minimum mean column displacement is bounded. The general question remains open. [Original question, p. 118](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf)

The input is a list of ordered rows and rationally weighted matches between positions in different rows. A trace is a set of matches that can all occupy common columns while every row stays in its original order. Let W be the sum of all positive match weights, and L the maximum number of positions in a row incident to those matches. A minimum cut computes D, the minimum total weighted absolute column displacement. Two deterministic row-shift runs and a maximum spanning forest give a feasible trace. For L ≥ 2 its score is at least W/[4(L−1)]. For L = 1 it takes all positive matches. With K = max(1, ceil(2D/W)) and W > 0 the score is at least W/(2K). The implementation tries all relevant widths and returns the best trace with explicit lower and upper certificates.

The sum P of the individual row-pair optima and the bound W−D/(N−1), where N counts active positions, are both upper bounds. The forest method also attains at least 2P/k on k active rows, and at least P/a when a forests cover the interaction graph. Exact reduction to a forest and its 2/k performance appear in earlier work. The manuscript distinguishes these results from the displacement bounds and proves that even one valid match per row pair can force OPT/W below 1/L + ε. [Kececioglu and Myers, §5.2](https://doi.org/10.1007/BF01188580)

## Manuscript and implementation

The [paper](docs/paper.pdf) contains the model equivalence, the cut construction, the conditional-expectation algorithm, the forest argument and the worst-case family. [Editable source](docs/paper.tex)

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

The example selects input matches 0, 1 and 3, of total weight 9. The upper bound is also 9. The output contains column labels for **every original position**, the selected input indices, score, upper bound, sum of the pairwise bounds, cut displacement, best rounded expectation and the selected method. A selected shift run also reports its width. Supply weights as integers or Python fractions for exact arithmetic.

The checker exhausts the feasible alignments for 160 weighted test instances, compares the optimum of each objective independently, confirms the reported score and upper certificates, and tests duplicates, nonpositive weights, unused positions, offset-pair counts, and the fixed-label expectation in the probabilistic construction.

## Lean and Palomar

All 15 benchmark statements are **draft, uncompiled**. The Challenge, Solution, comparator configuration and paper-to-statement metadata are in [the Palomar directory](lean/palomar/TraceDistortion). The [proof draft](lean/TraceDistortion/Bounds.lean) has nine written proof bodies and six marked obligations. These concern the cut characterization, simultaneous offset averaging, the finite width search, the row-rank inequality, the forest gluing and counting argument, and the probabilistic obstruction. Some written proofs depend on these open obligations. The manuscript contains proofs of all these results. Polynomial running times are argued in the manuscript.

The metadata, source structure, copied shared definitions and correspondence of all target names were checked. Lean compilation and kernel verification are pending. To compare the copied definitions, run `python3 lean/scripts/sync_challenge_defs.py --check`.
