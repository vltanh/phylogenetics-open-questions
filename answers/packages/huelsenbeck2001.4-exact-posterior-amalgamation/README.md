# Exact common-core posterior amalgamation

**Question:** `huelsenbeck2001.4` — combine smaller overlapping Bayesian tree analyses.

**Result:** For rooted binary tree posteriors on any sunflower taxon cover (arbitrarily many analyses, arbitrary taxon counts, one nonempty common core), the unrestricted weighted forward-KL supertree objective has an exact optimum: the weighted Jensen–Shannon divergence of the induced core-tree laws. Every optimal local marginal replaces its core marginal by the weighted arithmetic mean and keeps its conditional topology law on every original positive-mass core. Missing core support is handled by explicit fillers.

A concrete attachment-list construction supplies actual binary supertrees, and a finite latent-core sampler attains the bound. The exact residual identity characterizes **all** optimal local marginals. Full supertree dependence remains free.

## Scope and prior work

Published methods already implement the broad 2001 proposal. Ronquist,
Huelsenbeck and Britton use weighted bipartition summaries. Karcher, Zhang and
Matsen fit subsplit Bayesian networks to overlapping topology posteriors.
[Ronquist et al. (2004)](https://doi.org/10.1007/978-1-4020-2330-9_10), [Karcher et al. (2024)](https://doi.org/10.1007/s11538-024-01338-5)

This package gives the exact unrestricted optimum of the forward-KL objective
on common-core covers. Karcher et al. explicitly allow positive weights;
normalizing those weights only rescales the objective. A restricted subsplit Bayesian network family can
have a larger optimum. The construction builds on established KL pooling
and Markov melding. [Abbas (2009)](https://doi.org/10.1287/deca.1080.0133), [Goudie et al. (2019)](https://doi.org/10.1214/18-BA1104)

The original objective is **forward** `KL(input || restricted output)`. Zero-support fillers can be required for optimality. The algorithm returns an optimizer of that objective; it does not recover, or claim consistency for, the posterior from a joint analysis of the original sequence data. The construction is a canonical subset of all amalgamations and is not claimed to maximize global entropy.

General overlapping covers, branch lengths, unresolved trees, restricted SBN optima, and global maximum-entropy amalgamation are separate extensions outside this theorem. The original broad question is Solved by verified published methods; our complete common-core optimization extension remains Claimed. Prior PRs #14, #26 and #60 concern different questions (Huggins squared path loss, Holder per-branch loss, and MC3 barriers); those results are not reused as new work.

## Files

- `docs/paper.tex` and `docs/paper.pdf`: complete mathematical draft and explicit scope.
- `lean/PosteriorAmalgamation/`: concrete trees, conditional-product sampler, and KL proofs.
- `checks/amalgamate.py`: exact rational sampler and command-line implementation.
- `checks/verify.py`: independent exact marginal/decomposition checks.
- `checks/independent_tree_audit.py`: integration-side audit against the entire five-taxon tree space.
- `lean/palomar/PosteriorAmalgamation/`: standalone Challenge, matching Solution, comparator and v0.4 metadata.
- `lean/scripts/sync_submission.py`: definition/signature audit and synchronization.

## Usage

Create JSON of the form

```json
{"analyses": [
  {"weight":"1/2", "posterior":[{"tree":[["a","b"],["c","x"]],"mass":"1"}]},
  {"weight":"1/2", "posterior":[{"tree":[["a","c"],["b","y"]],"mass":"1"}]}
]}
```

Then run:

```sh
python checks/amalgamate.py input.json --draws 10 --seed 1
python checks/verify.py
python checks/independent_tree_audit.py
python lean/scripts/sync_submission.py --check
# Requires the packages in checks/requirements.txt:
python checks/source_audit.py
```

Input masses are exact rationals. The reported KL value is floating point; distributions and sampler weights remain exact. Optional enumeration in the Python API is exponential in the number of local conditional supports and is used only for small checks.

## Mathematical and formal alignment

| Paper | Verified Lean declarations |
|---|---|
| Lemma 1: coordinate decomposition and label counts | `decompose_same`, `decompose_core`, `Tree.prune_count`, `Tree.Same.count_eq` |
| Theorem 2: simultaneous lift, normalized sampler, actual tree marginals | `Decor.sunflower_gluing`, `coupling_total`, `coupling_marginal`, `coupling_pushforward`, `sampler_tree_marginal` |
| Theorem 3: exact objective gap | `entropy_eq_KL`, `entropy_chain`, `barycenter_identity`, `loss_decomposition` |
| Corollary 4: exact optimum, all local optimizers, compatibility | `loss_lower_bound`, `loss_attained`, `loss_eq_iff`, `js_zero_iff` |

The formal tree model uses concrete binary trees with attachment lists on every backbone edge and on its root stem. The code includes a decomposition up to child swaps, literal taxon pruning, and retained-label multiplicities. Consistent plane orientations are coordinate choices. Finite conditional arrays represent the local tree atoms; inactive padded coordinates have mass zero. Candidate support domination is explicit: positive mass against zero mass has infinite KL in the manuscript and lies outside the finite-loss Lean identity. `Real.log 0` is never used as a substitute for that infinite penalty.

## Verification status

All 14 targets passed the fresh pinned build, target dependency audits and
sandboxed Comparator under both NanoDa and Lean's default kernel. The enforcing
whole-library audit covered 317 library and Solution declarations and allowed
only the three standard dependencies. All 42 original public library theorem
headers and all 14 submission targets are preserved. See [the source and model
review](docs/AUDIT.md) and [the verification receipt](checks/kernel-verification.json).

Executed checks:

- 63,040 binary-tree decomposition/core cases through six taxa.
- All 375 compatible three-petal tuples with three shared taxa and one private taxon per petal.
- 120 exact rational posterior cases, including 263 missing-core filler events.
- Independent whole-space audit: 105 global trees, 75 compatible local pairs, 100 rational posterior pairs.

Lean and Mathlib are pinned to `v4.37.0-rc1` / `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The submission record gives the scope of the schema, source-interface, PDF and archive checks.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex agents developed the draft, formalization, implementation and cross-checks. No independent human review or source-author endorsement is claimed. Apache-2.0; see the repository license.

## Submission bundle

[Review record and submission fields](docs/SUBMISSION.md) · [Portable source archive](submission/huelsenbeck2001.4-exact-posterior-amalgamation-palomar.tar.gz) · [Archive checksum](submission/SHA256SUMS).
