# Lean scope and standalone replay

`QuartetConfidence.Bound` proves the finite-alphabet inequality for the singleton cut case, the uniform binary and four-state values, and the universal \(1/4\) bound. `QuartetConfidence.Cuts` checks the labelled quartet cut configurations and proves the conditional and mixture bounds and the boundary witness. `QuartetConfidence.Tails` proves tail domination for sums of independent Bernoulli trials and the support-count implications of the two error events. `QuartetConfidence.Calibration` applies these results to a sequence of normalized per-site cut laws.

The proof in [README.md](README.md) connects the cut laws to the evolutionary model and ordinary parsimony scores, proves sharpness for the two error events, and lifts the result to simultaneous confidence sets on trees.

From `lean/`, run:

```sh
lake build
lake env lean scripts/Audit.lean
```

The archive contains the pinned Lake manifest, both exact Python checks and the matched Challenge and Solution. The Comparator configuration is `palomar/QuartetConfidence/comparator.json` and uses the toolchain's Lean, NanoDa and verified Con-Ron kernels. Verify the internal `SHA256SUMS` after extraction and run the same Lean commands in the extracted project's root.

Generate the archive and its detached checksum with `python scripts/pack.py`.
