# Verification record

## Performed

- Read McGahan's actual functions and parameter conditions on pp. 109–118 of the 2016 Indiana REU report, particularly pp. 112, 115, 117 and 118.
- Normalized the source's alternating `b`/`B` dilation notation, kept `x>0` explicit, and proved the algebraic RHS identity.
- Independently reviewed the inverse-transport inequalities, entropy identity, affine error, one-inflection argument, logarithmic concavity certificate, auxiliary-peak proof, Cauchy mean value step, elasticity peak and dilation crossing.
- Independently verified both nontrivial polynomial certificates with symbolic algebra; residuals are identically zero.
- Inspected key inverse-function, real-derivative, comparison/fencing, mean-value and limit APIs in the pinned Mathlib source.
- Ran the independent `checks/verify.py` checks and shared-definition synchronization check; results are recorded in `checks/results.json`.
- The pinned Lake build and axiom audit passed. The audit checked 306 project
  declarations. Lean and NanoDa accepted all 14 public targets in Comparator
  replay. The metadata passed v0.4 validation.

## Not performed

- Human review, original-author endorsement or Palomar submission.

The manuscript and the computational report describe the original checks.
The build, axiom audit and Comparator replay above cover the repaired proofs.

The numerical tests illustrate the analytic theorem; they do not certify it by sampling. No certified finite-precision root-isolation algorithm is claimed. The result is the literal positive-axis analytic crossing theorem, not a full discrete-gamma GTR identifiability theorem.
