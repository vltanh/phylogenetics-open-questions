# Palomar submission package

**Result classification: Claimed.** The draft claims a full-scope exact-method answer to `kupczok2008.2`; the original book result remains as an acceleration. See [STATUS.md](STATUS.md) for the exact claim and pending independent validation.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and contains the paper, pinned Lean project, executable checks, and independent Palomar files. `Challenge.lean` imports only Mathlib and restates the definitions and **45 aligned targets**; its 45 intentional `sorry` terms are the challenge holes. `Solution.lean` imports only Mathlib and literally replays all **14 proof modules** in the challenge namespace, with no proof holes. Every namespace and section is explicitly balanced, including the retained book modules.

The comparator lists every aligned theorem and permits only `propext`, `Quot.sound`, and `Classical.choice`. The v0.4 metadata records the successful pinned build, dual-kernel Comparator and full axiom audit. All **15 numbered paper results** are mapped in `docs/proof-map.json`.

## Exact and formal boundaries

The global model is proved sound and complete for the intrinsic metric of actual compatible-orthant walks. Classical Owen–Provan support completeness supplies the explicit `ShortGeodesics` hypothesis for BHV. Standard real quantifier elimination, root isolation, and sampling supply the theoretical finite algebraic backend and are not implemented in Lean.

The nonbook optimum 10 is certified by rational path and balanced-axis dual replay. A numerical MISOCP status alone is not an exact certificate. NRA `unknown` or timeout is no lower bound. The pinned build, all 45 Comparator targets and full 571-declaration axiom audit pass; no Palomar submission or service acceptance is claimed.

## Recreate the package

```bash
python lean/scripts/sync_palomar.py
python checks/verify_general.py
python checks/exact_verify.py
python checks/static_audit.py
python checks/package.py
python checks/package.py --check
```

The archive `submission/book-median-palomar.zip` is deterministic and includes the source tree plus `MANIFEST.sha256`. The manifest and `submission/SHA256SUMS` must match the final source snapshot. The archived NRA timeout is a historical runtime observation; the check suite does not rerun that expensive query by default.

## Reproduce formal validation

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/BookMedian/comparator.json
```

Use the pinned manifest and a provisioned Comparator. Both independent kernels accepted the original 45 targets. The explicit published geometric hypothesis and the real-algebraic backend boundary remain as documented above. The package has not been uploaded to Palomar.
