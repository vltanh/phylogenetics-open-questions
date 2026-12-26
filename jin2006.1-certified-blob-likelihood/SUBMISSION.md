# Palomar submission package

**Question:** `jin2006.1`. **Catalogue status:** Partial.  
**Verification status:** source-reviewed, uncompiled proof drafts.

- Project path: `jin2006.1-certified-blob-likelihood/lean`
- Challenge: `BlobLikelihood.Challenge`
- Solution: `BlobLikelihood.Solution`
- Namespace: `BlobLikelihoodChallenge`
- Comparator config: `palomar/BlobLikelihood/comparator.json`
- Registry metadata: `palomar/BlobLikelihood/formalization.yaml` (v0.4)
- Target count: 13
- Compiler: Lean `v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The independent Challenge imports only Mathlib. Its definitions are an exact copy
of the definitions module. The independent Solution also imports only Mathlib and
replays the full library proof source under the same challenge namespace; it does
not import the Challenge or the library. Intentional proof placeholders occur only
in the Challenge. The static synchronization audit checks this arrangement.

The configured permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`.
An actual kernel dependency audit remains to be run; this list is a policy for
verification, not a report from a completed `#print axioms` execution.

Generate the reproducible archive with `python scripts/package_submission.py`.
It includes the paper, pinned project, checks, metadata, and submission instructions.
Its manifest is `submission/CONTENTS.sha256`; its archive hash is
`submission/palomar-submission.zip.sha256`. Exact source and arithmetic audits
are reproducible without Lean. A full submission environment must run the compiler,
axiom audit, sandboxed Comparator, and NanoDa. None was run in this session.

The mathematical scope is the explicit finite JC gall and recursive binary-scaffold
model in the paper, together with the general finite-message context criterion.
Graph-library equivalence, general blob decomposition, unrestricted branch fitting,
and polynomial frontier-size claims are outside the package.

This archive is prepared for submission. It has not been sent to Palomar or accepted.
