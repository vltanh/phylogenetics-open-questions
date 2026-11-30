# Verification and formal scope

## Status

- Mathematical and source review: completed by the development agent and root agent.
- Lean, Mathlib: pinned v4.37.0-rc1; dependency lock copied from the reference project.
- Lean compilation and elaboration: **not run**, as requested.
- Kernel axiom audit, Comparator, NanoDa: **not run**.
- Palomar: archive prepared; **not submitted**.
- Peer review and exhaustive novelty certification: pending.

Do not describe this package as kernel verified. Absence of source proof holes
does not establish successful elaboration. Challenge placeholders are intentional.

## Independent mathematical review and corrections

The root agent independently reviewed the component factor orientation, the single
root-prior placement, the capped cost profiles, and the full pair support. The
review caught and resolved the following material gaps:

1. **Hard observations.** A finite wrong-tip penalty alone does not define the
   original problem. The added `repair_cost_bound`, `global_minimizer_feasible`,
   `hard_minimum_eq`, and `hard_pairs_eq` prove equivalence, including when either
   cut endpoint is a tip. `edge_law_hard_exact` uses the resulting hard semantics.
2. **Probability domain.** All mathematical weights were changed to real values.
   The exact Python implementation supplies rational instances.
3. **Outside messages.** Reversing a factor means transposition of its entries;
   it does not produce a row-stochastic reverse transition. The root prior is
   included once on its actual side. No marginal division is needed.
4. **Complexity.** All-edge score-free laws are linear for fixed alphabet/cost
   bound. The quadratic full-score bound is for one edge. The safe all-edge
   full-score bound is cubic.
5. **Tree boundary.** The implementation requires a nontrivial original root to
   have degree two. Thus a cut component never invents an unobserved terminal
   vertex represented as an observed Lean `Tree.tip`.
6. **Lean API.** A generic additive-homomorphism lemma distributes `mapDomain`
   through Finsupp sums of arbitrary index type. The specialized Mathlib lemma
   was insufficient. Source signatures were checked against pinned Mathlib.

The root agent found no remaining mathematical semantic gap in the repaired
global-minimum and hard-pair bridge. This is independent agent review, not human
review or a kernel result.

## Executed exact checks

`python checks/verify.py` passes:

| Check | Number |
|---|---:|
| Capped score and entire argmin-set equality | 58,264 |
| Complete tree-edge law against full history/reconstruction enumeration | 72 |
| Score-free law against the same independent enumeration | 72 |

The tree cases include 2 and 3 states, 3-, 5-, and 7-vertex trees, branch-dependent
asymmetric transition matrices with zeros, nonuniform root priors, and unit or
asymmetric bounded integer costs. Exact arithmetic uses `fractions.Fraction`.
The comparison oracle fixes leaves as hard constraints and enumerates internal
states independently; it does not reuse the capped recurrence.

An additional explicit witness verifies that zero-cost Fitch supports do not
determine the compatible optimal pair set. No performance benchmark is presented
as a mathematical proof.

## Executed packaging checks

- `python lean/scripts/sync.py --check`: all 12 independent targets match;
  copied definitions and full Solution proof text match their source. Its scanner
  found no proof holes or added axioms in the library or Solution.
- `formalization.yaml` validates against the official v0.4 JSON Schema; all JSON
  entry-point, lock, and Comparator files parse.
- The manuscript builds with two `pdflatex` passes. All six rendered pages were
  visually inspected: equations, the theorem mapping, footnote, and bibliography
  are legible with no clipped or overlapping content.
- `python checks/build_package.py` creates the deterministic archive and SHA-256
  manifest, then checks every archived byte against its source file. The archive
  includes the independent Challenge/Solution and the selection/source audit.

None of these packaging checks invokes Lean or establishes successful elaboration.

## Paper-to-Lean map

| Paper | Lean |
|---|---|
| Theorem 1, exact joint law | `edge_law_hard_exact` |
| Lemma 2, clipped scores and complete pair support | `normalized_edge_exact`, `message_normalize` |
| Lemma 3, exhaustive ancestral assignment semantics | `compute_correct` |
| Lemma 4, hard observations via repair | `global_repair_bound`, `hard_minimum_eq`, `hard_pairs_eq` |
| Lemma 5, finite distribution pushforward | `table_correct` |
| Corollary 6, supplied marked kernels | `marked_edge_law_exact` |

The finite generative model is explicit in `histories`; its arguments include
branch factors and root factors. The theorem does not posit a side-distribution
correctness hypothesis. Cost vectors minimize over explicit recursive assignment
spaces. `hardMinimum` minimizes over all repaired assignments; `repair_observations`
and `repair_fixed` prove this is exactly the set of hard-feasible assignments.

The static synchronizer compares the complete copied definitions and Solution
proof text. The Solution is standalone and uses the same independent inductive
definitions as the Challenge. Only the Challenge contains 12 intentional holes.

Arithmetic complexity analysis, probability-kernel construction from continuous
time, and refinement of the Python implementation to Lean are not formalized as
machine-level statements. The main numbered mathematical claims concern the
finite model and supplied real factors, precisely as in Lean.

## Provenance and limits

Maddison (1995), original abstract, verified. Original p. 480 full text remained
inaccessible; question wording and locator taken from `questions.tsv` at base
commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

Margulies et al. (2003), DOI 10.1101/gr.1602203, explicitly gives the total-score
distribution recurrence. A score-only new-solution claim was therefore rejected.
Royer-Carenzi, Pontarotti and Didier (2013), DOI 10.1016/j.mbs.2012.12.003, gives
node success calculations; the retrieved primary text was checked for overlap.
No full claim of literature novelty is warranted by this targeted search alone.

This is a partial catalogue resolution. Uniform sampling among complete optimal
histories requires multiplicities not retained here. Actual unbounded mutation
counts require supplied marked kernels; coefficientwise correctness does not
include their CTMC derivation or tail truncation guarantees.
