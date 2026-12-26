# Reproducing this Partial package

The original project is pinned to Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 18 original targets are
preserved. The independent Challenge contains exactly its 18 intentional holes.

```sh
python3 -B checks/verify.py
python3 -B lean/scripts/verify_sources.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/OriginalDefinitions.lean
lake env lake comparator --config=../checks/integration-evidence/comparator-both.json
python3 /path/to/formalize-math-paper/scripts/route_check.py check ../docs/paper_routes.tsv --accept ../docs/route_differences.tsv
cd ..
python3 checks/audit.py
python3 checks/build_submission.py --check
```

The original Comparator config requests NanoDa and the Lean default kernel.
`checks/integration-evidence/comparator-both.json` preserves every original
name and permission and additionally requests con-ron. Put its executable,
NanoDa and the pinned Lean tools on PATH. The whole-library audit imports all
four library modules and the Solution with `import all`, checking private and
generated declarations as well as public results.

`OriginalDefinitions.lean` copies the original omega-based root, terminal,
children and parent definitions and proves each equal to the repaired function
by `rfl`. Only proof certificates in finite indices differ. The exact independent
shared definition blocks and all original theorem headers are checked separately.

`checks/audit.py` needs PyYAML and jsonschema and performs static source,
metadata/schema and fidelity checks. It does not execute Lean or an external
kernel. The actual verdicts and log hashes are in `checks/kernel-verification.json`.
The original Python finite checker remains independent of the Lean proofs.

The deterministic `submission.zip` includes source, exact dependency pins,
metadata/schema, paper PDF/LaTeX and reports. It excludes caches/build products.
`SHA256SUMS` covers all payload bytes and `submission.zip.sha256` covers the ZIP.
After an intentional source edit, regenerate with `python3 checks/build_submission.py`
and rerun `--check`.

Verification does not change the catalogue scope: this is a Partial certificate
recognition result. It does not supply an inference procedure selecting one
network per indistinguishability class, and the original PR stays open.
