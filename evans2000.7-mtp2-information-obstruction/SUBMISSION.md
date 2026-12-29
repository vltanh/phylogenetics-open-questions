# Palomar submission package

**Question:** `evans2000.7`. **Mathematical status:** Partial.

Use project path `evans2000.7-mtp2-information-obstruction/lean`.
The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and preserves
its Lean toolchain, Mathlib revision, dependency manifest, and independent
Challenge/Solution structure.

| Role | Path within `lean/` |
| --- | --- |
| Independent Challenge | `palomar/MTP2Information/Challenge.lean` |
| Solution | `palomar/MTP2Information/Solution.lean` |
| Comparator configuration | `palomar/MTP2Information/comparator.json` |
| Registry metadata | `palomar/MTP2Information/formalization.yaml` |
| Axiom-audit entry point | `scripts/Audit.lean` |
| Shared-definition check | `scripts/sync_challenge_defs.py` |

The Challenge imports only Mathlib. Its six theorem placeholders are deliberate;
the Solution has the same six signatures and complete draft proof bodies.
The definitions are copied verbatim from the development. The metadata has been
validated against the official v0.4 schema. The Comparator configuration enables
NanoDa checking and permits only the standard Lean axioms.

**Prepared, not submitted.** The draft has been mathematically reviewed and its
source inspected against the pinned Mathlib revision. It has not been compiled,
checked by Lean's kernel, run through the axiom audit, or run through Comparator.
These are pending validation steps; the package does not claim successful formal
verification or Palomar acceptance. The paper and metadata state this explicitly.

The archive `palomar-submission.tar.gz` contains the entire question directory,
including the PDF and source, without build logs or caches. Verify its integrity
with `sha256sum -c palomar-submission.tar.gz.sha256` before extraction. Rebuild and
verification commands are in the README.

The formal claims concern the explicit finite MTP2 family and its exact Shannon
information. The broad sufficient-assumptions question remains open, and no
result for ordinary pairwise ferromagnetic Ising interactions is claimed.
