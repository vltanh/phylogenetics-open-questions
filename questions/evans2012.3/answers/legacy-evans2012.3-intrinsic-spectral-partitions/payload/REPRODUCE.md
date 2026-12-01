# Reproduce and verify

From this question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_alignment.py
```

The checks use only Python's standard library and exact rational arithmetic. `checks/spectral.py` is the reusable prototype; it computes tree/read covariance and validates a supplied rational positive-spectrum certificate before selecting complete eigenvalue blocks.

Build the manuscript:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Render the PDF with `pdftoppm -png docs/paper.pdf <temporary-output-prefix>` and inspect all pages after edits.

## Later Lean/Palomar verification

Lean and Mathlib are pinned at `v4.37.0-rc1`; `lake-manifest.json` pins exact dependency revisions. These commands have **not** been run for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SpectralPartitions/comparator.json
```

The audit imports every proof module with `import all`, traverses all library declarations and Solution targets, and rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. The comparator requires its normal sandbox support. Challenge definitions are copied from `Defs.lean`; the Challenge imports only Mathlib. Its deliberate target holes are not proof-library admissions.

Palomar project path: `evans2012.3-intrinsic-spectral-partitions/lean`.
Metadata: `lean/palomar/SpectralPartitions/formalization.yaml` (v0.4).
The prepared package is a draft for submission, not evidence of acceptance or completed kernel verification.

## Archive

After any changes, run:

```sh
python3 checks/package.py
```

This creates `submission.zip`, an entry-level SHA-256 manifest, and the archive checksum. Files are ordered and ZIP timestamps fixed. Build artifacts, caches, and the archive itself are excluded. The complete directory, including paper, proofs, checks, and metadata, is included.
