# Exact duplicate-label reduction

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal results cover fibre and move identities, named-clade recovery and conditional likelihood estimates. The tree insertion count supplies the application to deletion. The construction removes label redundancy for exact duplicates while retaining branch coordinates. It gives no approximation guarantee for near duplicates.

**Question `whidden2015.3`: Partial. Scoped mathematical results: Claimed.**

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Research and prior-work audit](RESEARCH.md) · [Verification boundary](REVIEW.md)

Identical sequences need not form a clade. This package removes exchangeable taxon names from the sampled topology while retaining all leaves, branch lengths and ordinary substitution histories.

## Results

- On a canonical coloured topology with its **full unsorted branch chart**, the exact posterior density is `m(C) w(C,b)`, with `m(C) = product(n_c!)/2^s(C)`. Uniform relabelling recovers the original continuous posterior. Topological and length-decorated stabilizers must not be confused.
- Raw NNI destination counts obey `m(C) k(C,D) = m(D) k(D,C)`. This cancels the multiplicity correction in a continuous MH sampler with independent branch proposals. The supplied code computes exact colour counts, canonical representatives, proposal multiplicities and ordinary finite-state likelihoods.
- Named clade support is recovered without enumerating label permutations: count clades of the requested colour profile and divide by `product(binomial(n_c,a_c))`.
- **Deleting duplicates and restoring them as a clade can have total variation error arbitrarily close to one.** For `m` copies of sequence `00` plus anchors `10,01`, ordinary CFN evolution, a uniform unrooted topology prior and iid `Exp(1/[12(2m+1)])` branch lengths give duplicate-clade posterior probability at most `64/[64+49(2m−2)] < 1/m`. Any monophyletic restoration has error greater than `1−1/m`. A second theorem permits arbitrary normalized continuous priors supported on sufficiently long finite branches.

PIQMEE (Boškova and Stadler, 2020, [doi:10.1093/molbev/msaa136](https://doi.org/10.1093/molbev/msaa136)) is an earlier substantial answer under its one-origin haplotype assumption. General symmetry quotient and MH principles are also prior work, including [van Iersel et al. (2026)](https://arxiv.org/abs/2608.12430). This package credits them and supplies the exact unrestricted-position construction and deletion obstruction for this question.

## Run

```sh
python duplicate_trees.py
python checks/verify.py
python checks/package.py --check
```

The sampler accepts arbitrary rooted binary tree sizes and can represent an unrooted tree by fixing an outgroup. Colours must preserve sampling dates, covariates and priors as well as the sequence. Its standalone demonstration is a smoke run, not a convergence benchmark. All coordinates are retained; no speedup or general mixing guarantee is claimed.

Exact checks cover 11,463 labelled trees, 188 colour classes, 1,247 directed colour-NNI edges, 8,066 labelled-clade queries and 960 metric states for the lift, including tied lengths. The all-size deletion inequalities are compared with ordinary CFN pruning through `m=6`, and shared-length exponential integration is separately checked on 123 topologies. An iterative 10,000-tip case verifies the absence of a built-in small-tree limit.

## Lean and Palomar

`lean/DuplicateQuotient/` proves the finite-fibre continuous-measure identity, weighted move balance, clade-count algebra, uniform spin-sum bounds, continuous evidence bounds and deletion inequalities. The paper's Section 5 and [REVIEW.md](REVIEW.md) identify the concrete tree/probability bridges supplied in prose. No theorem in the library or Solution has an admission or custom axiom. The independent Challenge has intentional theorem holes.

The pinned Lean and Mathlib version is `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The separately installed Palomar Comparator should use
`palomar/DuplicateQuotient/comparator.json`; this project does not install its runner.

The broader question remains open for near-identical sequences, dimension reduction of duplicate branching histories, and provably improved mixing. The method gives an exact reduction of label redundancy, not a bound on the number of remaining coloured shapes.
