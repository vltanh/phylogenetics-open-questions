# Lean scope

[Main.lean](lean/GusfieldAlleleParity/Main.lean) proves that choosing a phase preserves the input pair and that two derived columns from the same locus cancel their shared phase switch in the parity equation. With the allele trees fixed, it proves equivalence between the parity equations and absence of all four gametes. The ancestral zero anchor gives laminarity of the compatible supports. Lean also proves the numerical bound on the product in the Prüfer formula.

The [manuscript](docs/paper.pdf) supplies the equivalence to existence of a convex allele-labelled tree, the tree construction, exact search and polynomial elimination analysis, the identification of the product with the number of state-tree choices, and the homozygous NP-hardness reduction. The [proof map](docs/paper_routes.tsv) locates the corresponding results.

From `lean/`, run the pinned Lean toolchain.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/GusfieldAlleleParity/comparator.json
```

From the package root, run `python3 checks/verify.py` and `python3 checks/independent.py`. The standalone archive contains the manuscript and the pinned dependency manifest. Verify its embedded checksums from the extracted source directory with `sha256sum -c SHA256SUMS`.
