# When unresolved trees defeat object-weighted minimum evolution

**Question:** `denis2003.2` (2003). **Status:** Claimed, with pinned Lean, axiom and Comparator verification. The precise scope is admitting unresolved **candidate** trees under positive object weights, with a binary source tree.

## Result

Object-weighted least-squares minimum evolution can prefer a strictly positive unresolved tree to the exact binary tree that generated the distances. This occurs already on four taxa and survives arbitrary binary subtree decorations, so there are examples for every number of taxa, with exactly one degree-four vertex in the incorrect candidate.

The package gives more than a counterexample:

- **Exact quartet classification for every positive diagonal variance matrix.** The star is safe on every positive quartet iff the reciprocals of the three opposite-pair variance sums satisfy the triangle inequalities. Every wrong binary quartet has strictly larger fitted length under unrestricted WLS.
- **Sharp object-weight range.** After ordering weights `0 < a ≤ b ≤ c ≤ d`, only the split pairing extremes versus middle weights can be lost. Every quadruple with `d/a ≤ 7 + 4√3` is safe from this star obstruction, and the bound is sharp.
- **Positive family.** Weights `(1,r,r,r²)`, `r ≥ 4`, replace the true internal-edge contribution `h` by `8rh/(r²+4r+1)`. All fitted branches stay positive when pendant lengths are at least `h`; the internal-edge multiplier can be arbitrarily small.
- **Literal rational witness.** Weights `(1,4,4,16)`, split `03|12`, and all five true branches of length `1` give fitted star lengths `(26,41,41,56)/33`. The star total is `164/33 < 5`.
- **Sharp local robustness.** For these weights, the star remains shorter than the fitted true quartet whenever pairwise errors have sup norm below `h/2`; the boundary attains equality. This is a score-order result, not a positivity guarantee throughout that whole error box.
- **Nonnegative binary-fit obstruction.** On the same rational input, both wrong binary refinements have an actual NNLS minimizer with these four pendant lengths and internal length zero. Thus nonnegative refitting can make ME choose an incorrect binary candidate even when unresolved candidate topologies are not listed separately.

See [the paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), [scope and research record](RESEARCH.md), and [paper–Lean correspondence](COVERAGE.md).

## Exact diagnostic

```sh
python diagnose.py 1 4 4 16
python checks/verify.py
python lean/scripts/sync_package.py --check
```

`diagnose.py` accepts positive rational taxon weights and reports the three exact star-underfitting inequalities. It does not implement a large-tree estimator or provide a general statistical recovery guarantee.

The independent checks passed 90 general star fits, 270 binary fits, 270 complete quartet comparisons, 8,855 ordered weight cases, 97 positive family members, 30 literal decorated binary-tree cases, 256 error-box vertices, all 64 NNLS active faces of the two wrong quartets, and 100 constrained loss-gap identities. They solve normal equations independently by exact Gaussian elimination and compute actual paths on the decorated graphs. They do not replace the proofs or kernel validation.

## Formal scope and validation

The Lean project proves statements about the actual finite WLS objective. It verifies normal equations explicitly and proves their minimization and uniqueness implications. The independent Challenge imports only the three theorem-free definition modules. Exported Solution statements are literal copies of the Challenge types. Sharing these modules preserves the identity of generated match helpers used by the finite path matrices.

The four-block extension uses the same supported-cut incidence model in the paper and Lean. The standard correspondence of compatible edge splits with reduced tree path matrices is explicit background; general graph datatypes, probability-limit consequences and refinement of the Python code are not formalized. The paper explains the literal all-order tree construction, and the exact checks independently build it.

All ten library modules and the Challenge/Solution targets build on the pinned toolchain. The enforcing audit checks all 227 library and Solution declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. Comparator accepts all 18 original target statements with both NanoDa and Lean default kernels. All 62 original library theorem signatures and all mathematical definition bodies are unchanged; definition declarations gained `noncomputable` where real division requires it. Proof repairs preserve the manuscript arguments. Only the Challenge has intentional specification holes.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_package.py --check
lake env lake comparator --config=palomar/NonbinaryME/comparator.json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`, following the Fischer reference layout. The package includes an independent Challenge, matching Solution, enforcing audit, Comparator configuration and v0.4 metadata. The Palomar handoff is in [SUBMISSION.md](lean/palomar/NonbinaryME/SUBMISSION.md). No external submission has been made.

## Prior work and interpretation

The original 2003 paper was read during integration. Section 2 defines binary candidate and source trees, model (3) has exactly the variance `1/(wi wj)` used here, and Section 5 (p. 76) proposes relaxing the tree-degree hypothesis to permit nonbinary trees. Our positive star witness disproves the unrestricted extension that admits unresolved candidates. Its fitted branches are positive, so all three original length conventions agree on the witness. The separate problem of nonbinary truth with an exclusively binary candidate set remains outside this result.

General WLS inconsistency (Gascuel–Bryant–Denis, 2001), general consistency criteria for linear length scores (Willson, 2005), and least-squares edge-estimator theory (Mihaescu–Pachter, 2008) are credited. Novelty of this explicit classification and family is provisional pending specialist review. No catalogue entry is marked solved by this package.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI agents selected the question, developed the argument, wrote the Lean draft and manuscript, and performed independent mathematical and source review. No human peer review or author endorsement is claimed. Apache-2.0; see [LICENSE](LICENSE).

## Downloadable submission bundle

[`submission.zip`](submission.zip) contains this complete question directory, including the paper,
verified proof sources, independent Challenge/Solution, metadata and reproducibility checks. The archive's
project path is `denis2003.2-nonbinary-me-obstruction/lean`.
[`submission-manifest.json`](submission-manifest.json) records every source-file SHA-256, and
[`submission.sha256`](submission.sha256) records the archive checksum. Rebuild and verify every
archived byte with `python checks/package_submission.py`.

[`REVIEW.md`](REVIEW.md) records independent review and validation limits. The bundle is prepared
for submission; it has not been submitted to Palomar or externally reviewed.
