# Lean scope and standalone replay

The Lean library proves the degree and sign of the separating polynomial for an ordered list of disjoint integer runs. It proves that a matching signature identifies a reference cluster among arbitrary finite subsets and that grouping by signature gives the exact multiset intersection. It also proves the prefix subtraction identity for a native interval. The [mathematical exposition](README.md) supplies the block-cut graph construction, word-RAM analysis and correspondence to the Python input representation.

From `lean/`, run the build and axiom audit.

```sh
lake build
lake env lean scripts/Audit.lean
```

The standalone archive contains the pinned Lake manifest, exact Python checks and the Challenge and Solution. The Comparator configuration is `palomar/IntervalMoments/comparator.json` and uses Lean, NanoDa and verified Con-Ron from the pinned toolchain. Verify the internal `SHA256SUMS` after extraction. Run the same Lean commands in the extracted project root.

Generate the archive and its detached checksum with `python scripts/pack.py`.
