# Verification record

Checked 30 November 2026. **Result status: Claimed**, for the four-state extension in the source’s original homogeneous molecular-clock setting. The result remains unpublished.

## Formal execution and fidelity

The full pinned Lean/Mathlib `v4.37.0-rc1` build and target dependency audit pass for all **36 original targets** (initial batch3606, final package batch3607). Independent Comparator accepts all 36 with both **NanoDa** and **Lean default** kernels. The enforcing whole-library/Solution audit covers **198 declarations** and permits only `propext`, `Classical.choice` and `Quot.sound`. Library and Solution have no admissions or added project axioms; the independent Challenge has 36 intentional placeholders.

All **55 original library theorem statements** and all 36 target headers are preserved against immutable PR231. The definition module, Solution and Comparator configuration remain byte-identical to the original source. Challenge’s definitions and theorem types are unchanged; its comment now points to current execution evidence. Three closed finite-enumeration helper lemmas were added for ZMod2. Proof repairs give the correct finite-universe representation, current equivalence-sum and nonnegative-product APIs, explicit finite-sum domains and existing nonnegativity facts, and controlled ring/conditional normalization. No model, target hypothesis or conclusion changes.

The pinned Mathlib revision is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. `source_audit.py` verifies all target headers, copied section contexts, shared definitions, proof-source hygiene and strict Comparator configuration. It does not invoke Lean; execution is recorded here. Reproduction commands are in [submission.md](submission.md).

## Independent exact checks

The standard-library checker passes again:

- Nine explicit finite latent experiments on 2, 4 and 8 states: normalization, direct independent draws versus pruning, cell mass, swap symmetry and autocorrelation.
- 324 invariant-cell cases against an independent denominator-eight grid.
- 81 four-state pooled count vectors and 81 exact JC pair cases, including empty categories, clipped maxima and rational fidelity grids.
- 25 binary correction recoveries.
- Twelve actual five-leaf CFN/JC/K2P/K3P likelihood comparisons, including projected marginals and fixed/optimized deletion orders.
- A positive unequal-arm JC example: probability 263/2000 exceeds the invalid equal-arm bound 11/100.
- The16-site example with a feasible finite-positive clock incumbent about 28.439 times the rejected topology bound.

These computations independently check the executable. They do not replace the universal proofs or establish Python extraction.

## Source and formalization boundary

The complete original article was read directly: ii67 imposes the molecular clock, ii71 requests four-state symmetric extensions and ii72 separates clock violations. Equal cherry kernels are retained at every recursive step. The formal model proves the actual independent-edge generative sum and its mass/swap identities. For a raw tree, path-sum observation maps, graph parsing and the recursive Python loop remain explicit manuscript/implementation applications. Pair-cell optimality is over the specified symmetry/mass relaxation, not the full tree model. The exact JC pair result uses the closed fidelity interval; strictly finite positive-edge models retain the upper bound without endpoint attainment claims.

The refreshed literature review found general decomposition bounds and prior JC triplet fitting, with different scopes. No complete published resolution of this precise cherry correction was verified; see [literature.md](literature.md). This supports Claimed, without a specialist priority claim or a literature-solved designation.

## Artifact checks and credits

Official v0.4 metadata validation, exact source/target checks, rebuilt seven-page PDF visual inspection and deterministic archive/manifest verification pass during integration. All seven rendered pages were viewed; no overfull boxes, undefined references or missing characters remain. Evidence is retained under `~/.local/state/agent-scratch/phylogenetic-pr-integration/multistate-cherry/`; build caches and private scratch are excluded from the archive.

The original team developed the mathematics, source and executable with separate AI review. Integration checked the original paper/model/targets, repaired elaboration and executed the build, audits, both kernels and companion checks. Work used OpenAI Codex at the maintainer’s direction. No human specialist endorsement or external Palomar submission is claimed.
