# Verification record

## Completed

- Independent mathematical review of the first-event law, cubic inverse, exact image, minimum-copy classification, outgroup fibres and error certificates.
- Static review against the pinned Mathlib source of the intermediate-value theorem, logarithm/exponential facts, derivative combinators, and ordering/positivity interfaces. Concrete source issues found during review were corrected.
- Exact labelled-block CTMC calculations: 144 full probability laws covering all positive allocations with at most four copies at 36 rational parameter pairs. Each phase enumerates actual allowed pairs and integrates its transient equations; it does not evaluate the manuscript formula as its oracle.
- 36 rational bisection inversions, 108 residual certificates, 25 outgroup fibre points, one exact equal-law witness and four infeasible inputs. See `checks/results.json`.
- Exact public theorem-header synchronization between the library, independent Challenge and Solution, with a theorem-free Challenge import boundary.
- Source scans excluding admitted proofs, added axioms and native-evaluation shortcuts from the proof library and Solution. Deliberate Challenge holes are counted separately.
- Formalization metadata checked against the published v0.4 JSON schema.
- PDF rebuilt, rendered and visually inspected page by page.
- Deterministic archive and member hashes checked against the source files.

## Not run

Lean elaboration, compilation, kernel checking, the executable axiom audit, Comparator and NanoDa were not run. The proof files are complete **source-reviewed drafts**, not kernel-verified results. No external Palomar submission, acceptance, peer review or original-author endorsement is claimed.

## Formal model and exact paper correspondence

The Lean definitions describe the complete finite first-event experiment: terminal survival, two transient internal states, early absorption and the root pair races. The internal kernels satisfy the displayed differential equations, initial conditions and semigroup law. Algebraic evaluation of this finite experiment gives the probability formulas; all inverse and design results are proved from these definitions.

The identification of those transition equations with the standard Kingman coalescent uses its ordinary exponential-race definition. We do not formalize a general continuous-time probability-space construction. Likewise, statistical recovery of rankings, the standard multinomial maximization fact, and refinement of the Python code are outside the Lean targets. These boundaries are stated in the paper rather than hidden in theorem hypotheses.

All five numbered manuscript results have matching Lean proof drafts. The source-to-result table is in Section 6 of the manuscript; `lean/palomar/CollapsedClock/targets.json` records every public theorem and its source module. The Challenge imports only `CollapsedClock.Defs`, which has definitions and no research-result theorems; the Solution imports the completed proof library and uses identical statements.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

On an ordinary TeX installation, build the manuscript with two runs of `pdflatex docs/paper.tex` in a temporary output directory. On the current minimal runtime the build additionally used the already prepared format and font-map paths. Neither TeX logs nor raster review images are part of the submission archive.
