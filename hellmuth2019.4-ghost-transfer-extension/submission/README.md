# Palomar review package

**Catalogue status: Partial.** The ghost-completion existence theorem is complete as a mathematical argument and Lean source draft. Lean compilation and kernel verification have not been run, as requested. This package has not been submitted externally.

The archive `palomar-submission.zip` contains one question directory with the manuscript, all five proof modules, independent Challenge/Solution files, metadata, pinned dependencies, an axiom-audit driver, executable construction and checks. Every payload file is recorded in `bundle-manifest.json`; `SHA256SUMS` records the archive and manifest hashes. The zip has fixed timestamps and file permissions and can be rebuilt byte for byte.

## Review sequence

From the question directory:

```bash
python checks/verify.py
python checks/audit_sources.py
python lean/scripts/build_submission.py --check
```

The graph checks use only Python's standard library. Metadata auditing additionally uses PyYAML and jsonschema. To edit the proof source, modify `lean/GhostTransfer/`, then regenerate the independent Palomar files with:

```bash
python lean/scripts/sync_palomar.py
```

The submitted interface names are `GhostTransfer.Challenge` and `GhostTransfer.Solution`, both using namespace `GhostTransferChallenge`. Comparator has **16 theorem targets and 50 unchanged definitions**. Exactly the 16 Challenge theorem bodies are intentional holes; the Solution and library have no admissions or custom axioms. Metadata uses formalization.yaml v0.4. The permitted standard axiom set is `propext`, `Quot.sound`, and `Classical.choice`; it is a policy, not an executed axiom report.

## Deferred formal execution

These commands are supplied for the reviewer; they have **not** been run:

```bash
cd lean
lake update
lake build
lake env lean scripts/Audit.lean
```

The toolchain is `leanprover/lean4:v4.37.0-rc1`; Mathlib and transitive dependencies are pinned in `lake-manifest.json`. Comparator can be run with `palomar/GhostTransfer/comparator.json` using the reviewer's installed Comparator runner. NanoDa is requested by that configuration. No Comparator or NanoDa result is claimed.

## Scope to preserve during review

The theorem concerns directed multigraph networks permitting parallel arcs. It proves an actual graph and reconciliation, not a conditional statement assuming an already correct host. Strict dates along all arcs and contemporary donor/recipient overlap are explicit. It does not assert a simple/binary output, minimum reticulation, the equal-hybrid-parent temporal-network convention, or inference from unlabeled data. The paper-to-Lean table and metadata map every main claim to its declaration.
