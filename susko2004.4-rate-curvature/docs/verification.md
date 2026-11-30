# Verification record

## Mathematical review

The paper and Lean implementation use the same definitions and proof route: differentiate the actual exponential-sum correction, factor its numerator into a positive prefactor times a quadratic, classify that quadratic, and use exponentially tilted weights for the finite-support tail. An independent agent checked the second derivative, JC69 scaling, root cases, minimum-atom convention, weighted-variance bound, and relation to prior work.

Every numbered statement is mapped to named declarations in the manuscript and Palomar metadata. The phase-count table and the two-change conclusion are direct consequences of the root classification plus the strict decrease and inverse of the odds function. No claim about a general number of changes for more than two true rates is made.

## Executed checks

- Exact rational arithmetic: 27 comparisons of the raw derivative numerator with its quadratic factorization, also checking the completed-square identity.
- The rational witness: mean one and three exact polynomial values with signs +, −, +.
- Classifier boundaries: subthreshold, threshold double root, both simple roots at time zero, a true invariant atom, and zero/one/two positive-time changes.
- Extreme rational input: scaling the witness rates by 10^400 preserves the exact two-change classification and returns null with explicit warnings for unavailable floating-point displays.
- Seventy-digit Decimal centered differences of the actual correction at three distances, confirming all three curvature signs.
- Static source audit: independently copied definitions, identical Challenge/Solution/implementation signatures, matching Comparator targets, dependency pins, and absence of proof holes/custom axioms in implementation and Solution.
- Mathlib source lookup at pinned commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 for the calculus and finite-sum API names.

The executable checks are in checks/verify.py and checks/audit_sources.py. Their output is recorded in checks/results.txt. The plot generator is separate and illustrates the exact example.

## Not executed

No Lean compilation, elaboration, kernel checking, axiom-audit execution, Comparator execution, or Palomar submission was performed. The intentional Challenge holes are unproved tasks for a verifier; the implementation and Solution have no such holes. Source review can miss elaboration or tactic failures. Thus this is a verified mathematical and source-reviewed formalization **draft**, not a kernel-verified proof.

The instructions and scripts for compilation, axiom inspection, and Comparator comparison are included so these remaining checks can be performed without redesigning the package.
