# Verification record

Date: 2026-11-29. Lean and Mathlib: `v4.37.0-rc1`.
The Lake manifest names this project `LikelihoodFaces` and retains the pinned
dependency revisions.

## Lean compilation and proof scope

All six library modules compiled successfully in dependency order with
`lean -j1 -DautoImplicit=false`: `Defs`, `Components`, `Weights`, `Average`,
`Main`, and `Classification`. Both Palomar modules also compiled, using
`-R palomar` for their module root. These were direct compiler invocations
against the installed pinned dependencies. The portable
[`verify.py`](../lean/scripts/verify.py) reproduces the sequential commands,
then runs the axiom audit and statement-synchronization check.

The Solution contains no proof holes. The independent Challenge contains
exactly five intentional theorem holes. Its graph, likelihood, and minimum
definitions are copied from the proved library by the synchronization script.
The synchronization check passed.

The axiom audit passed for all 14 declarations listed in
[`Audit.lean`](../lean/scripts/Audit.lean). Each uses only `propext`,
`Classical.choice`, and `Quot.sound`. No audited result depends on `sorryAx`
or a custom axiom.

The verified statements concern the explicitly defined graph random-cluster
likelihood, including actual connected components and their monotonicity.
The paper identifies the tree Markov equivalence, the established parsimony
identity for leaf-observed phylogenetic trees, and the algorithm's runtime as
external background. Those claims are not presented as additional Lean
theorems.

## Comparator result

The completed comparison command was:

```sh
cd lean
python3 scripts/compare_exports.py --per-theorem
```

The helper used the pinned toolchain's `leanexport` and Comparator's documented
`--challenge-from-export` and `--solution-from-export` options. Each of the five
configured theorems was compared in its own batch. Every batch retained the
original permitted axioms, definition-hole list, builtin targets, primitive
targets, and sandbox. All ten exports succeeded.

| Declaration in `LikelihoodFacesChallenge` | Statement comparison | Axiom check |
| --- | --- | --- |
| `likelihood_bound` | Success | Success |
| `maximum_attained` | Success | Success |
| `full_classification` | Success | Success |
| `uniform_r_classification` | Success | Success |
| `support_invariance` | Success | Success |

All five Comparator reports record `sandboxed: true`. For every batch, both
the `Lean default` and `nanoda` recheck stages were blocked before their
checker programs could start. Bubblewrap reported exactly:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

Each inner Comparator report therefore has overall judgement `failure`; the
helper returned exit code 1 and overall judgement `not-accepted`. Full
Comparator acceptance remains blocked by this platform restriction. The
independent kernel rechecks have not passed. The preceding direct Lean kernel
compilation and standard-axiom audit are complete.

The full machine-readable result, including each batch's unmodified Comparator
report, is [`comparator-report.json`](comparator-report.json). The inner reports
mark source-build and export stages as skipped because they received the
already generated exports. The helper's outer `exports` records show successful
exporter exits and artifact sizes. The largest export was 44,586,715 bytes;
the cumulative child peak resident memory was 2,076,024 KiB. The earlier attempt
to export all five Solution targets together terminated with `SIGKILL` during
the Solution export; the memory-reduced per-theorem attempt completed every
export and comparison.

Export-mode comparison verifies the exported declarations and their proof
dependencies. Source compilation and definition synchronization were checked
separately; no fresh sandboxed source rebuild is claimed. No sandbox setting or
permitted-axiom list was weakened, and no external submission was made.

To repeat the comparison while saving its report in this directory:

```sh
cd lean
python3 scripts/compare_exports.py --per-theorem --report ../checks/comparator-report.json
```

## Implementation and manuscript checks

`python3 checks/classify.py --verify` passed all 136 exact parameter cases.
The tests compare the two-cut implementation against both the random-cluster
cut sum and an independently computed Markov state-assignment sum. They include
unobserved components, partial and internal observations, no observations,
two, three, and four states, and fractional parameter plateaus. These finite
checks validate implementation cases; the unrestricted theorem is supplied
by the Lean proof.

The six-page draft PDF was regenerated after the final scope and theorem-map
edits. LaTeX reported no undefined references or layout warnings. All six
rendered pages were visually inspected for clipping, overflow, and table
legibility. Two other research agents independently reviewed the mathematical
argument and model boundary. No human review is asserted.
