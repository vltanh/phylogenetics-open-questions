# Exact cherry-count uncertainty under bounded rooted tree error

Question: **`mckenzie2000.1`**, McKenzie and Steel (2000), statistics / random phylogenies.

This package computes **every cherry count attainable within a rooted Robinson–Foulds ball**, with actual witnessing trees. It then maximizes an exact Yule or rooted PDA p-value over those counts. Given a justified coverage-failure bound δ for that ball, adding δ yields a conservative test without assumptions about reconstruction bias or independence.

**Status: partial research result; source-reviewed Lean draft, not compiled.** The general combinatorial argument and independent exact computations are complete. Estimator-specific calibration of the radius remains open. No claim of specialist-confirmed novelty, kernel verification, Comparator acceptance, or Palomar submission is made.

## Results

- At a contracted node with `s` singleton children and `t` retained nonleaf blocks, with `s+t ≥ 2`, the achievable new-cherry counts are exactly `0…floor(s/2)` if `t>0`, and `1…floor(s/2)` if `t=0`. The proof constructs an actual binary refinement for every feasible count.
- A bottom-up finite-state algorithm computes all possible final counts for every finite tree and every radius. Its certificate proof handles contractions that are later recreated. The root is retained and never charged.
- The radius in the CLI counts **deleted clades**, equal to **half the rooted RF symmetric-difference distance** on binary trees with the same leaves.
- Exact lower-tail, upper-tail, and probability-ordering two-sided tests are available. If the candidate set covers the true count except with probability δ, a base test of size α has robust size at most α+δ; reserve δ from α or add it to the maximized p-value.

For `((a,(b,c)),(d,(e,f)));`, half-RF radius 1 permits **only two cherries**. Radius 2 permits one, two, or three. A generic ±radius bound would miss the stronger radius-one conclusion.

## Run

Python uses only its standard library:

```sh
python checks/cherry_ball.py \
  --newick '((a,(b,c)),(d,(e,f)));' \
  --radius 1 --model yule --coverage-failure 0
python checks/verify.py
python lean/scripts/sync_palomar.py --check
```

Use `--model pda` for the rooted uniform-tree null. Branch lengths are ignored. Inputs must be rooted and binary with distinct labels. The code returns all feasible counts, their witnessing Newick trees, and adjusted p-values as exact fractions. A nonzero `--coverage-failure` is an externally justified bound; the program does not infer it from bootstrap support.

The sparse DP is intended for modest reconstruction radii. A loose scalar-state bound is `O(n^3 (k+2)^7)` operations and `O(n^2 (k+2)^3)` stored states, before explicit witness bookkeeping. No optimal complexity or large-radius performance claim is made.

## Verification and proof coverage

The independent checker uses direct clade-set differences, not the DP recurrence, to compare **120,364 source–target pairs**, covering all labelled targets on 2–7 leaves and every source shape. It verifies **117 radius cases**, **274 witness trees**, **75 local refinement profiles**, and **71 exact null/tail checks**. Results are in [checks/verification.json](checks/verification.json).

The Lean draft proves the paper's five numbered results in eight submitted declarations. The implementation and Solution contain no theorem holes or added axioms. The standalone Challenge has eight deliberate placeholders. Static synchronization verifies copied definitions and exact theorem signatures. **Lean compilation, axiom audit execution, and Comparator replay have not been run**, following the requested draft workflow.

| Paper result | Lean declaration |
|---|---|
| Theorem 1: exact local counts | `refinement_iff` |
| Theorem 2: actual binary-tree substitution | `expansion_cherries` |
| Theorem 3(a): DP/certificate equivalence | `states_iff` |
| Theorem 3(b): all complete counts | `possible_iff` |
| Theorem 4: polynomial state bounds | `state_bounds` |
| Theorem 5: coverage-aware size control | `robust_event_bound`, `robust_level`, `robust_level_reserved` |

The formal objects are binary shapes, actual binary macros, and their substitution/certificate rules. The standard labelled-cluster common-contraction characterization of rooted RF is cited background, explicitly outside the Lean language. The Python code is independently tested, not extracted from Lean. The classical Yule/PDA laws and ordinary exact p-value validity are credited background; the formal testing theorem takes base size and coverage bounds as stated hypotheses.

## Paper and Palomar package

- [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex): manuscript with complete proofs, scope, sources, and declaration mapping.
- `lean/`: Lean and Mathlib pinned to `v4.37.0-rc1`, with a lockfile.
- `lean/palomar/CherryUncertainty/`: independent Challenge, matching Solution, Comparator configuration, and v0.4 `formalization.yaml`.
- `submission.zip`: self-contained draft submission project and accompanying paper/checks.

Verification commands, to run before claiming a verified submission:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CherryUncertainty/comparator.json
```

Project path: `mckenzie2000.1-cherry-uncertainty/lean`. The metadata states `draft-uncompiled`; the package has not been submitted.

## What remains open

The original question is broader than bounded-error robustness. It remains necessary to establish a valid reconstruction-radius/coverage guarantee for a chosen estimator and sequence model, assess power, and address root uncertainty, missing taxa, and unrooted trees. No catalogue entry is marked solved by this package.

Older Yule catastrophe questions were considered and deferred: standard binomial-thinning formulas alone would not resolve the author's finite-time model or goodness-of-fit question. The selection and source audit are recorded in [SOURCES.md](SOURCES.md).

## Credits and license

The-Anh Vu-Le directed the research. OpenAI agents developed the argument, draft Lean code, executable checks, and manuscript. No independent human review is claimed. Apache-2.0, as in [LICENSE](LICENSE).
