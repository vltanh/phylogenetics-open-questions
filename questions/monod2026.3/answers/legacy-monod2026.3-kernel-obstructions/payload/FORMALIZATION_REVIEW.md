# Formalization review and scope

**Source-reviewed, uncompiled draft.** Three agents participated in mathematical/source review; no human line-by-line review, Lean elaboration, kernel check, axiom-dependency execution, Comparator run, or NanoDa run is claimed. The user explicitly did not require compilation.

## Statement correspondence

`lean/scripts/targets.json` maps each of the 42 formal targets to a numbered paper result. `sync_challenge_defs.py --check` compares the generated independent Challenge and separate Solution to the library statements **verbatim**, and compares all shared definitions from `Defs.lean`, `Nugget.lean` and `Cube.lean`. The Challenge imports only Mathlib, repeats definitions under their original namespace, and has intentional proof placeholders. The Solution imports the actual proof library and never imports the Challenge.

The main finite-metric theorem proves strict ultrametric coordinates and actual oscillation distances directly from the metric axioms. It does not assume that an embedding exists. Finite certificates prove the coordinate range equals the displayed matrix before evaluating its quadratic. The Laplace theorem includes the positive rescaling and exponential/power identity. The nugget converse handles repeated/projectively equal observations by zero-distance classes. The fixed-taxon bridge proves the paired-coordinate realization for each `n ≥ 7` independently of the external radial theorem.

## Proof modules

| Module | Mathematical scope |
| --- | --- |
| `Defs` | Explicit coordinate model, finite supremum, quadratic forms, strict ultrametrics, named examples and features |
| `Geometry` | Span certificates, projective invariance, coordinate repetition, strict caterpillar construction, finite-metric isometry, common-height normalization |
| `Radial` | Two-group quadratics, exact size thresholds, continuous-at-zero consequence, all-positive-exponent obstructions |
| `Nugget` | No-regularity all-metric/all-taxa iff; sum-of-squares converse with zero-distance classes |
| `Cube` | Paired half-coordinates and fixed `n ≥ 7` supremum-norm realization |
| `Witnesses` | Rational tree distance certificates, energy values, every-bandwidth Laplace witness, positive binary extension, squared-distance tripod |
| `Features` | Shift invariance, projective injectivity and permutation equivariance of centered coordinates |

## Explicit external boundaries

1. The standard equivalence between positive strict ultrametric coordinates and positive fully resolved equidistant rooted trees is used as a geometric interpretation; Lean proves the coordinate inequalities.
2. The fixed-`n ≥ 7` **continuous radial classification** uses Misiewicz (1989). Only the new coordinate bridge is a formal target. No Lean axiom assumes Misiewicz's conclusion.
3. The classical L1 negative-type property and Schoenberg's equivalence are used in the small-taxon positive background and in interpreting obstruction families. The explicit finite negative Gram certificate is independently formalized.
4. The characteristic-Gaussian measure-theoretic theorem is cited prior work. Lean proves the centered feature map properties, not Gaussian universality or characteristicness.
5. Algorithm operation counts are output-size accounting and are not formal complexity targets.

The source library and Solution contain zero `sorry`, `admit`, declared axioms, unsafe evaluators, or native-decision oracles. The 42 `sorry` terms in the independent Challenge are deliberate. `scripts/Audit.lean` and the Comparator configuration are supplied for future compiled checks; their outcomes have not been asserted. Source inspection of pinned Mathlib APIs and exact rational computation support the draft, but cannot replace elaboration.
