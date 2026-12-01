# Palomar submission package

**Prepared proof draft; uncompiled and not submitted.** Complete proof text is
included, but no Lean elaboration, kernel, Comparator, NanoDa, or Palomar
acceptance is claimed. The original question remains **Partial**.

| Field | Value |
|---|---|
| Repository | `vltanh/phylogenetics-open-questions` |
| Question | `witch-ng.2` |
| Project directory | `witch-ng.2-certified-selection/lean` |
| Challenge module | `CertifiedSelection.Challenge` |
| Solution module | `CertifiedSelection.Solution` |
| Comparator configuration | `palomar/CertifiedSelection/comparator.json` |
| Metadata | `palomar/CertifiedSelection/formalization.yaml` |
| Exported targets | 20 |
| Toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib revision | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Status | Partial; source-reviewed mathematical proof draft |

Use the exact committed revision reported in the PR. The parent publication
workflow supplies the final archive and checksums for that revision.

## Independence and statement correspondence

The Challenge imports only Mathlib and repeats the shared definition block from
`CertifiedSelection/Defs.lean` verbatim. Its 20 intentional proof holes are the
submission targets. The Solution imports the proof library and supplies exactly
the same statements. It does not import the Challenge. The permitted axiom list
is limited to `propext`, `Quot.sound`, and `Classical.choice`; this prospective
configuration is not a completed kernel audit.

`THEOREM_MAP.md` maps the numbered paper claims to the exported declarations.
`checks/static_audit.py` checks definitions, signatures, exported targets,
metadata mapping, absence of proof admissions, and dependency pins without
invoking Lean. Passing this audit establishes textual consistency only.

## Scope of the mathematical targets

The targets cover nonnegative finite path-score monotonicity, coefficient
envelope domination, exact score/identifier ordering, a sufficient top-k
frontier certificate, cancellation of a common positive consensus normalization,
and explicit smoothed nested-training families on which the stated greedy
hierarchical rules miss better models. The replication construction includes
arbitrarily many hidden leaf occurrences and quantitative score separation.

The certified path-score envelope does not certify HMMER's final adjusted score,
including its null2/domain reconstruction stages. Heap code, the Forward
implementation, floating-point arithmetic, profile conversion, and empirical
biological accuracy are outside the Lean targets. Generic exact HMM search and
branch-and-bound have prior literature; see `LITERATURE.md` for attribution.

## Future verification and submission gates

```bash
# From the question directory; no Lean compilation:
python checks/verify.py
python checks/static_audit.py

# In an environment with the pinned toolchain and fetched dependencies:
cd lean
lake build
lake env lean scripts/Audit.lean
```

Run the installed Comparator with
`palomar/CertifiedSelection/comparator.json`, enabling NanoDa as configured.
After successful checking, submit the verified revision through the Palomar
service's current interface. No such build, Comparator invocation, or external
submission has been performed in this package preparation.

## Review priorities

Check the exact finite-path score model and nonnegative-coefficient assumptions;
the optimistic bound's identifier tie rule; the distinction between a sufficient
frontier certificate and verification of the heap loop; the explicit training
counts and smoothing; and the recursive replication theorem for every positive
copy count. Compare each statement with the paper, especially the boundary
between raw path scores and the production HMMER scoring pipeline.

## Packaged deliverable

`palomar-submission.zip` contains the entire question package: paper, Lean
project, independent targets, pinned dependencies, executable checks, source
audit, review notes, and license. `MANIFEST.sha256` hashes every payload file;
`PALOMAR.sha256` hashes the archive. No external submission was made.

```sh
python checks/build_package.py
python checks/build_package.py --check
```

The builder uses a fixed file order and timestamp and excludes build caches
and temporary files. Regenerate it after changing any payload file.
