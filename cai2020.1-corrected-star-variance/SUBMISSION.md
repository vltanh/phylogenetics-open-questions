# Palomar handoff

This package is **Partial** for `cai2020.1`: it gives corrected finite coalescent
laws, exact finite-locus moment calculations, a whole-data finite counterexample,
and finite/conditional certificates toward the intended asymptotic comparison.
The source-reviewed Lean draft is **uncompiled**. No kernel, Comparator, Nanoda,
or external submission success is claimed.

## Independent environments

- Library namespace: `StarVariance`.
- Challenge: `StarVariance.Challenge`, namespace `StarVarianceChallenge`.
- Solution: `StarVariance.Solution`, the same namespace in a separate environment.
- Comparator: `lean/palomar/StarVariance/comparator.json`.
- Metadata: `lean/palomar/StarVariance/formalization.yaml`, schema `v0.4`.
- Toolchain and Mathlib dependencies: `lean/lean-toolchain` and `lean/lake-manifest.json`.

The independent Challenge and Solution import only Mathlib. Both contain the
complete theorem-free definitions from `Defs`, `TwoDemeDefs`, and `SeriesDefs`,
plus the finite-expectation definition from the beginning of `Moments`. The
Solution contains the actual proof bodies from `Moments`, `Main`, `TwoDeme`, and
`Series`; it does not import the Challenge or the answer library.

All **93 public theorem targets** are included. Challenge placeholders are
intentional. No corresponding admission occurs in the proof library or Solution.
The static synchronization script compares generated definitions, signatures, and
proof bodies against their source. This establishes packaging fidelity, not Lean
elaboration or kernel acceptance. The large finite `decide` certificates may be
expensive to reduce in a future formal run.

## Reproduce the source checks

From the question directory:

```sh
python lean/scripts/sync_and_audit.py
python lean/scripts/sync_and_audit.py --schema /path/to/v0.4.schema.json
```

The second invocation requires PyYAML and jsonschema. Use the official schema:
<https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json>.
`checks/palomar_source_audit.json` records the completed static-check status.

If the core library is changed, regenerate with:

```sh
python lean/scripts/sync_and_audit.py --write
```

Update source-review records, metadata, and the archive after any change. An
independent reviewer checked the finite-law/variance semantics. The resulting
whole-gene mean, distinctness, and normalizer certificates close the distinction
between source-centred second moments and actual variances for the two witnesses.

## Probability and analytic boundaries

The finite indicator-moment theorem has explicit common-mean and off-diagonal-row
hypotheses. The six-taxon whole-data theorem separately enumerates the complete
gene law and verifies both first moments and second moments, so its variance gap
does not assume those covariance rows.

The finite CTMC certificate verifies the coefficient initial values, support, and
generator equations for the reachable recursion. Its interpretation as a
continuous-time network-coalescent probability uses the stated backward-system
uniqueness and graph/process bridges. The Hermite comparison has explicit
`HasSum` representations and a first-coefficient identity as hypotheses. Gaussian
identification, sampling consistency, positive-edge continuity, and the cubic
Python implementation's refinement/complexity are not claimed Lean proofs.

These boundaries belong in any submission description; source verification must
not be described as a formal closure of the original asymptotic conjecture.

## Optional future formal execution

The following commands are supplied for handoff and were **not executed**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditSolution.lean
```

Run Palomar's supported Comparator installation on the supplied JSON. Its
permitted standard-axiom set is `propext`, `Quot.sound`, and `Classical.choice`.
This is an anticipated whitelist, not an observed dependency report; actual
dependencies remain unknown until kernel audits run.

## Deterministic archive

After the paper, metadata, and check records are final:

```sh
python checks/package.py
```

This writes `submission/cai2020.1-corrected-star-variance.tar.gz`, a payload manifest,
and the archive checksum. The archive excludes caches, compiler outputs, LaTeX
auxiliaries, and itself. The script reopens it and compares every payload with the
working copy. It can be regenerated after copying the directory into the repository.
Creating this archive does not submit it to an external service.
