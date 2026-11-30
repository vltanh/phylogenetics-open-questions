# Palomar submission preparation

Status: **source-reviewed, uncompiled proof draft**. The package is prepared for
review. Lean compilation, Comparator, Nanoda and the axiom audit remain unrun.
There has been no external Palomar submission.

## Layout

The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.

- `docs/paper.tex` and `docs/paper.pdf`: the manuscript and exact proof boundary.
- `lean/UstarQuintet`: canonical definitions and substantive proofs.
- `lean/palomar/UstarQuintet/Challenge.lean`: independently copied definitions,
  importing only Mathlib, followed by 19 target statements with deliberate holes.
- `lean/palomar/UstarQuintet/Solution.lean`: the same statements proved from the
  substantive library; it never imports Challenge.
- `lean/palomar/UstarQuintet/comparator.json`: all 19 target names, with permitted
  standard axioms `propext`, `Quot.sound`, `Classical.choice`, and Nanoda enabled.
- `lean/palomar/UstarQuintet/formalization.yaml`: official schema-v0.4 metadata,
  source credits, boundaries, review status and paper-to-Lean mapping.
- `lean/scripts/Audit.lean`: `#print axioms` for every substantive theorem and
  Solution target. Its output has not been claimed or fabricated.
- `checks/formalization-v0.4.schema.json`: the official schema copied for offline
  validation; source URL appears in its `$id` field.

Challenge and Solution define the same declaration names in **separate Lean
environments**, as required for comparison. Do not import Challenge and Solution
into the same Lean file. Challenge's copies are not thin aliases to theorem
definitions imported from Solution.

## Version pins

`lean/lean-toolchain` pins `leanprover/lean4:v4.37.0-rc1`.
`lean/lake-manifest.json` pins Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and every transitive dependency.
The manifest was inherited from the requested reference project.

## Completed preparation

From this directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge.py --check
python checks/check_package.py
python checks/package.py
```

The first command performs independent mathematical computations. The next two
compare exact generated definitions and theorem interfaces, scan for proof holes
outside Challenge, and validate metadata against the official v0.4 schema. None
elaborates Lean or determines actual theorem axiom dependencies. The final
command builds `submission.zip`, `submission.zip.sha256`, and `MANIFEST.sha256`,
and checks archive bytes against source files.

## Remaining verification before a machine-verified claim

With the pinned Lean toolchain available, enter `lean/` and run:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then run `leanprover/comparator` against
`palomar/UstarQuintet/comparator.json`, using its documented invocation for the
installed comparator revision. Its Challenge and Solution environments must
remain separate. Inspect the actual axiom audit and Comparator/Nanoda output,
repair any elaboration failures, and update metadata only after these checks
succeed. No specific successful output is anticipated here.

## Scope for review

Theorem 5 formalizes all seven roots on the fixed unrooted skeleton and every
parameter triple in `(0,1)^3`. Extending its biological interpretation to an
unknown unrooted skeleton uses the cited USTAR consistency/topology theorem.
Identifying the polynomial maps with MSC split probabilities uses the cited
published table. These are stated literature dependencies and are not Lean
axioms. The new algebra and the literal finite witness are the proof targets.

Challenge target statements are generated from the substantive theorem headers,
and its canonical definitions are copied byte-for-byte by
`lean/scripts/sync_challenge.py`. The manuscript's result-to-target mapping is
also recorded in the metadata. The exact paper claims are Theorems 1, 2, 5 and
Propositions 3, 4, 6, 7; the credited biological bridges and implementation
observations remain explicitly outside that formal claim.
