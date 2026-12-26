# Recovering displayed splits from the taxon-index BROOQS matrix

Partial answer to [brooqs.4](../../../questions/brooqs.4.json). The taxon-index BROOQS matrix recovers the displayed splits of a circular tree mixture when the minimum positive split weight exceeds four times the combined product, sampling and spectral error. A shifted spectral approximation can retain this entire split system. A separate sign test certifies a dominant split.

For binary level-one networks with cycles of size at least four and a single sampled descendant per hybrid, the separated split system gives the tree of blobs, cycle orders and hybrid blocks on cycles of size at least five. General long-branch recovery, several sampled descendants per hybrid and choosing a cutoff without a certified margin remain open.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](SOURCE_AUDIT.md) and [proof map](docs/FORMALIZATION.md)
- [Decoder](checks/taxon_splits.py) and [Lean statements](lean/TaxonSplits/Main.lean)
- [Comparator configuration](lean/palomar/TaxonSplits/comparator.json) and [alignment](lean/palomar/TaxonSplits/formalization.yaml)
- [Source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

## Decoding

Give `decode_f(f, threshold)` a symmetric zero-diagonal matrix of quartet sums indexed by taxa and a nonnegative isolation cutoff. Use Python fractions for exact arithmetic. The output consists of the nontrivial cut splits, represented by the side avoiding taxon zero, and ordered cycle blocks with their hybrid block where identifiable. For a spectral approximation, `spectral_proxy(f, rank)` returns the reconstructed matrix, truncation radius, shift, signed coefficients and directions. Include the radius in the error budget. Numerical rounding needs its own allowance. A leading eigenvector alone gives a sign partition under the dominant-split condition.

## Local checks

The rational checks use the Python standard library. The spectral experiments use [NumPy](checks/requirements.txt). Run from the package directory.

```sh
python3 -B checks/verify.py
python3 -B checks/replay_spectral.py
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

Lean proves the quartet expansion, isolation identity for circular splits, recovery, spectral truncation and sign criteria, and a joint finite-sample guarantee. The biological reduction to a tree mixture, the graph interpretation of the split union and the eigensolver are outside the formalization. The local replay uses the pinned toolchain and manifest. The Challenge contains comparison placeholders. The library and Solution are audited separately.
