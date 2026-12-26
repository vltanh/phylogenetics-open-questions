# Independent review record

Date: 2026-11-29. Review performed by OpenAI ChatGPT agents; no human peer review is claimed.

## Mathematical and source review

The root agent and a separate research agent independently checked the interval-extension argument, simultaneous-date
induction, component summaries, nearest-leaf balancing including endpoint cases, the four
inequalities defining feasible root intervals, and the actual edge enumeration and accumulator
traversal. The mathematical input is a supplied nontrivial positive weighted tree. The result
does not address unknown topology or noisy distance fitting.

The paper follows the same proof route as the Lean draft. A final cross-review added the
explicit `descendant_rate_obstruction` lemma for the example's full lower bound `R ≥ q`. The source review corrected a
multiplication-order mismatch in the feasible-age induction. Complexity, rational closure, the
graph parser and equivalence of the Python implementation are expressly outside the Lean targets.

## Completed checks

- Independently reran `python -B checks/verify.py`: 90 trees, 1,045 edges, 93,367 root-interval
  comparisons with direct interval propagation, 1,135 date witnesses, 17,765 below-optimum
  position checks, and one exact primal/dual certificate for the rejected reduction.
- `python -B lean/scripts/sync_palomar.py --check`: 16 exact statement interfaces, literal
  independent definition copies, and no source proof holes or custom axioms in library/Solution.
- Validated metadata against the official formalization.yaml v0.4 JSON schema. The optional
  actual-axiom list is omitted because a dependency extraction has not been run.
- Compiled the LaTeX paper and rendered every page for visual inspection; mathematical text,
  formulas, references and theorem mapping are legible and unclipped.
- The archive builder checks every archived byte against its source and records SHA-256 hashes.

## Pending verification and scope

Lean elaboration/compilation, kernel validation, executable axiom inspection, Comparator and
NanoDa were not run, as requested. Source review and exact independent arithmetic checks are
not a substitute for those checks. The prepared enforcing audit accepts only `propext`,
`Quot.sound` and `Classical.choice`.

The original journal discussion could not be retrieved; the corresponding question was read in
the authors' STOC precursor. The research record distinguishes these sources. Historical novelty
remains provisional pending specialist literature review. No external submission is claimed.
