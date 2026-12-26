# Exact NJMerge by quartet compatibility and the cost of testing a proposal

Partial result for [njmerge.3](../../../questions/njmerge.3.json).

Every pairwise-compatible quartet profile is reachable from disjoint constraints under a strict integer metric with unique minima. Exact compatibility on these states is NP-complete. A polynomial test of the next proposal after a globally compatible history would imply P = NP by a Turing reduction. An exact rule always finds an admissible merge on compatible inputs. The subset recurrence is exponential in the number of labels remaining after eliminating taxa with a fixed mate.

## Exact mode

[The solver](checks/reachable.py) scans the pairs in neighbor-joining score order. It rejects pairs on opposite sides of any row. It drops a row whose side is the selected pair and relabels the remaining rows. An exact compatibility test decides whether to accept. A pair passes exactly when a displaying tree can realize it as a cherry. Every maximal sequence of accepted joins on a feasible input reaches a single label. Reversing the recorded joins gives a binary tree displaying the input constraints.

During a compatibility query, if every row mentioning `y` pairs it with the same label `x`, remove those rows. Grafting `y` beside `x` restores them. This also handles a private label, which has just one occurrence. Repeat until every remaining label has different mates across its rows. This temporary reduction leaves the NJ score order unchanged.

With `m` initial quartets and `k` taxa in the residual rows, memoization takes `O(m + (m+1)3^k)` row and mask operations and `O(m + 2^k)` storage in words and masks. A mask may use `k` bits. Hash table operations have expected constant cost. These bounds exclude the NJ score computation and the cost of supplying the quartet representation. Scalability on large datasets is open.

## Reproduce

The examples use the Python standard library. Run these commands in the package directory.

```sh
python3 checks/reachable.py --exact checks/example.json
python3 checks/reachable.py --nj checks/example-certificate.json
python3 checks/reachable.py checks/example.json
python3 checks/verify.py
```

The [source profile](checks/example.json) is incompatible. The [certificate](checks/example-certificate.json) gives a disjoint starting profile and an integer metric forcing NJMerge's pairwise heuristic to reach that profile. The exact run on the starting profile rejects the identification of the copies of `e` and returns a compatible tree. The default command constructs the certificate for a nonempty profile of string labels.

The `--exact` input is a list of rows `[a,b,c,d]` representing `ab|cd`. The `--nj` input supplies `initial_labels`, `initial_quartets` and `metric` as in the certificate. Labels are distinct strings or integers. Supply a symmetric nonnegative matrix with zero diagonal in the specified label order. Strings such as `"3/2"` encode rational distances. The output numbers leaves from zero in input order and records joins with fresh identifiers. An incompatible input returns `compatible` set to false.

For larger binary constraints one can supply all displayed quartets. Taxa in no row still belong in `initial_labels`. Producing all quartets can require quartic space in a tree's leaf count.

## Evidence

See the [paper](docs/paper.pdf), [source](docs/paper.tex), [formal scope](docs/formalization.md), [literature](docs/research.md), [local verification](docs/submission.md) and [exact checks](checks/verification-results.json).

The [graph checks](checks/verify.py) compare proposed pairs with actual cherries in displaying trees. They include a cycle of quartets with no private labels that reduces to an empty profile.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The metadata checks use PyYAML and jsonschema. The Lean project pins its toolchain and Mathlib.

```sh
python3 lean/scripts/sync_targets.py --check
python3 checks/audit_source.py
python3 checks/verify.py
python3 checks/package.py --check
(cd lean && lake build)
python3 checks/comparator.py
```

The package uses the [Apache 2.0 license](LICENSE).
