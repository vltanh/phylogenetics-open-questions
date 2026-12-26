# Shared anchors for probabilistic consistency

This package addresses the initial pair-posterior bottleneck in question `probcons.2`. Shared sequence anchors approximate the unmasked consistency transform with a uniform entrywise error bound. A block-diagonal correction and low-rank factors perform subsequent rounds without further posterior requests. The result is partial because the original masked consistency and all-pairs guide-tree construction remain open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone archive](submission.zip) · [Archive checksum](submission.sha256)

## Run the exact-rational prototype

```sh
python3 algorithm/anchor_consistency.py
python3 algorithm/anchor_consistency.py algorithm/example.json
```

The six-sequence demonstration makes nine pair calculations with two prescribed anchors. The all-pairs calculation would make fifteen. Subsequent consistency rounds and the fixed-guide profile merges reuse the sampled posteriors. The demonstration uses a symmetric three-state pair-HMM on two letters.

A JSON input can supply `anchors` or choose a sample count with `samples`. Omitting both `anchors` and `seed` uses independent uniform draws and reports a confidence bound. Set `seed` for a reproducible schedule. The confidence fields are empty for prescribed anchors and fixed seeds. You can supply `guide_tree` or use the balanced tree derived from input order.

## Formalization

Run `lake build` from `lean/` with the pinned toolchain and Mathlib revision. Lean verifies finite matching marginals, bounded independent sampling, identity-reset stability, the compact factorization, score regret and tie screening, and the one-letter oracle examples. The manuscript gives the operation counts and explains the scope of the guide tree, prototype, and oracle model.

Check the bundle with `sha256sum -c submission.sha256`. After extracting it, run `sha256sum -c MANIFEST.sha256` from the package directory. Rebuild it with `python3 checks/package.py`.
