# Verification and exact fidelity boundary

## Mathematical review

The parent agent and a separate research agent reviewed the mathematics and pinned Lean interfaces. The independent review found no mathematical gap or concrete source-interface defect. Every PDF page was rendered and visually inspected. These are source reviews, not kernel checks.

The three polynomial probability maps use the fixed sampling design `(2,1,1)`; changing topology does not relabel the sampled counts. The outgroup law is derived by its separate pendant survival probability `xy`. The boundary equality is exact at wrong-model `y=1` and true-model positive lengths.

The likelihood proof gives a uniform upper bound `score(q,pooled(q))` for every true-model point, strictly below the wrong model's saturated score. This closes the distinction between beating every individual parameter and beating the profile supremum. The uniform test obstruction uses the literal finite sum over ordered category samples, not an assumed abstract continuity hypothesis.

## Finite Lean scope

Every numbered paper assertion is mapped to exact declarations in Section6. The borrowed `Model.lean` / `Inverse.lean` provide complete proofs for the finite first-event law and image rather than assuming them as axioms. `Topology.lean`, `Likelihood.lean`, and `Testing.lean` prove the new finite claims. The challenge imports theorem-free `Defs.lean` alone; the solution imports `Main.lean`; all target headers and hashes are synchronized.

The paper clearly separates probability-limit consequences. LLN, central-binomial anti-concentration, conditional binomial test-size principles, Hoeffding, Borel–Cantelli, the general construction of the Kingman process, and Python-to-Lean refinement are not included. The finite-experiment uniform-testing theorem itself is included in full. Thus the Lean draft is not advertised as a kernel verification of all stochastic asymptotics.

## Executed independent checks

See `checks/results.json`:147 exact labelled CTMC laws,16 true open-zone points,82 exact empirical-region/inverse checks,1071 exact conditional test-size checks, and two symbolic alias identities. The360-locus example's log-likelihood gain is about0.03077044; this logarithmic value is a numerical diagnostic, while region membership and its strict likelihood inequality have exact proofs.

`sync_targets.py --check` audits independent import boundaries, identical statement headers, forbidden proof placeholders, and the permitted-axiom configuration. `package.py --check` validates formalization metadata against bundled schema v0.4 and verifies every archive byte and manifest hash. PDF compilation and page rendering are layout checks only.

## Lean build and audit

All 70 configured Solution targets passed the pinned build and local axiom audit. Comparator, NanoDa, external submission and independent human review are pending. The `sorry` tokens occur only in the deliberately unsolved public Challenge. All library and Solution proofs are complete drafts with no `sorry`, `admit`, custom axiom, or `native_decide`.
