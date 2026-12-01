# Verification record

## Status

**Source-reviewed, uncompiled Lean draft.** No Lean elaborator, Lean kernel,
Comparator, or NanoDa was run. These files must not be described as
kernel-verified. Separate agents reviewed the mathematical proof and the
paper/source correspondence. No human review is claimed.

The proof development and Solution contain zero admission tokens and no
new axiom declarations. Challenge has exactly 22 deliberate `sorry`
placeholders, one per target. The permitted-axiom list is the intended
standard allowlist (`propext`, `Quot.sound`, `Classical.choice`); an
executed transitive axiom audit is still pending.

## Exact computational checks

Run `python3 checks/verify.py` from this directory. All arithmetic is
rational; this is a finite independent check, not a proof of the infinite
parameter statements.

| Check | Instances passed |
| --- | ---: |
| Literal hidden-state pruning versus Fourier site probabilities | 96 |
| Full 16-coordinate Parseval identity | 18 |
| Arbitrary asymmetric and boundary competitor comparisons | 18,432 |
| Low-loss pair equalization | 1,000 |
| Completed-square identities | 1,000 |
| Positive symmetric gap bounds | 206 |
| Full-tree robustness bounds | 2,048 |
| Classifier, threshold/tie, and root-bracket checks | 8 |

The checker independently establishes the exact example's `1/1000`
Euclidean robustness radius. The classifier's floating-point edge values
and displayed radius approximation do not enter any certificate.

## Static package checks

`python3 checks/static_check.py` compares all 22 theorem headers in the
library, Challenge and Solution after whitespace normalization. The
Challenge imports only canonical `Defs`; the Solution imports the proof
library. The same check verifies target sets, axiom-audit coverage,
admission absence, proof-free definitions, and pinned dependencies.

For schema validation, supply the downloaded official v0.4 schema:

```sh
python3 checks/static_check.py --schema /path/to/v0.4.schema.json
```

This optional mode needs PyYAML and jsonschema. It checks
`lean/palomar/EuclideanRepulsion/formalization.yaml`. The metadata schema
is the official [formalization.yaml schema](https://github.com/mathlib-initiative/formalization.yaml).

## Paper correspondence

| Paper result | Principal Lean statements | Scope checked |
| --- | --- | --- |
| Proposition 1 | `pruning_formula`, `mixture_formula`, `parseval`, `cross_swap` | Actual five-edge hidden-state model, source moments, full site loss, cross-target relabelling |
| Lemma 2 | `pair_symmetrize` | Equalization inequality; `x<2w` is established inside its proof |
| Lemma 3 | `uniform_reduction` | All five arbitrary competing edges, including zero/unit boundaries |
| Theorem 4 | `uniform_identity`, `uniform_min`, `uniform_min_eq`, `uniform_strict`, `global_projection`, `uniform_realizes`, `uniform_legal` | Global optimum and strict comparison for smaller-target topologies |
| Theorem 5 | `source_bounds`, `contrast_budget`, `cubic_root`, `cubic_injective`, `source_true`, `source_false`, `phase_diagram`, `phase_boundary` | Two regimes, tie, legal positive finite fit, exact threshold |
| Corollary 6 | `data_dependent_true`, `data_dependent_false` | Arbitrary-source certificate when `W<C²/2` |
| Theorem 7 | `uniform_gap`, `global_gap`, `gap_pos`, `gap_mono_rival`, `global_gap_both`, `metric_stability` | Explicit gap for both losing topologies and metric perturbation argument |
| Exact example | `rational_example`, `rational_gap_bounds` | Certified wrong topology and exact moment-gap inequalities |

The metric theorem is stated in Lean for an arbitrary metric space. Its
specialization to the 16-coordinate Euclidean space uses the explicit
Parseval identity; the paper makes the factor of 16 and radius factor of
8 explicit. The branch-length logarithmic restatement and continuity
remarks are explanatory consequences, not additional numbered formal
theorems. The Python program is not itself formally verified.

## Independent review findings incorporated

The review checked strictness at star competitors, all closed parameter
boundaries, the small-loss budget, unique cubic root, and nonnegative-root
range. It verified that the largest-block candidate is feasible and that
the symmetrization proof covers every asymmetric competitor. The stronger
data-dependent certificate was added after review. Both losing topology
gaps are explicitly covered by `global_gap_both`, including the smaller
third target through `gap_mono_rival`.

The draft uses `Fintype.sum_bool` from the pinned Mathlib source, and the
review checked the relevant intermediate-value and square-root API names.
These source inspections cannot rule out elaboration errors.

## PDF

The six-page PDF was built from `docs/paper.tex` with two pdfLaTeX passes.
The final build had no overfull boxes or unresolved references. All six
pages were rendered with Poppler and visually inspected for clipping,
equation overflow, and table readability. The author line is explicitly
an automated research draft with human review pending.

## Subsequent kernel checks, not run here

From `lean/`, the reference-layout commands are:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EuclideanRepulsion/comparator.json
```

These are future checks, not completed verification. Comparator may need
its documented sandbox dependencies. The user explicitly allowed a
source-reviewed draft without compilation; no requested mathematical
scope has been silently changed to a compiled-proof claim.
