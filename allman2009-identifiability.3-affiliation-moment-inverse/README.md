# Strict affiliation recovery from four-vertex contrasts and stars

**Catalogue status: Partial.** The precise finite positive binary affiliation subclass below has a claimed complete reconstruction theorem. The broader question `allman2009-identifiability.3` includes other random-graph models and is not declared solved.

The result gives an explicit inverse for the within-group and between-group edge probabilities from four-vertex population moments, with any finite unknown number of groups and arbitrary positive proportions. Repeated proportions and both assortative and disassortative rates are allowed. After rate calibration, stars recover the full multiset of proportions from at most `max(4, 2r+1)` vertices, where `r` is the number of distinct proportions. Competitors may have any finite number of positive groups.

## The useful identity

Let `S_k` be the k-edge star moment, `P_3` the three-edge path moment, and `V=S_2−S_1²`. On the entire nonuniform locus,

`beta = (S_3−P_3)/V`.

After centering the observed edges at beta, the triangle/wedge ratio equals `alpha−beta`. On the uniform locus, the known mean-centered four-cycle/triangle ratio gives the corresponding inverse. The exact observable degeneracy is `alpha=beta`, when the latent groups disappear.

For `p=(1/6,1/6,1/3,1/3)`, `alpha=4/5`, `beta=1/5`, the decoder recovers all rates and the annihilator `(X−1/6)(X−1/3)`, including multiplicity two for each group size.

## Prior work and scope

The 2009 source is [Allman–Matias–Rhodes](https://doi.org/10.1214/09-AOS689). The [2011 follow-up](https://doi.org/10.1016/j.jspi.2010.11.022) already answers generic random-graph identifiability and strict affiliation cases with two groups, known proportions, or uniform proportions (including unknown group count). Those results are credited. General graph-homomorphism uniqueness is also established background. The contribution claimed here is the explicit nonuniform four-vertex contrast and the effective reconstruction bound covering repeated unequal proportions against arbitrarily large finite competitors. No exhaustive novelty or first-ever qualitative-identifiability claim is made.

Required: at least two groups, positive normalized group proportions, and distinct within/between probabilities. Edge probabilities may lie at 0 or 1. Exact population moments are used. General block matrices, zero-mass groups, finite-sample statistical guarantees and optimal observation sizes remain outside this result.

## Files and reproduction

- [Paper source](docs/paper.tex) and [paper](docs/paper.pdf).
- [Lean model definitions](lean/AffiliationMoments/Defs.lean), finite-sum proofs, and [full reconstruction interface](lean/AffiliationMoments/Main.lean).
- Independent Palomar Challenge/Solution, pinned dependencies, metadata, comparator configuration and axiom-audit entry point under `lean/`.
- [Research audit](RESEARCH.md), [formal coverage](COVERAGE.md), and [verification](checks/VERIFICATION.md).
- Exact rational [reference decoder](checks/recover.py), [input example](checks/example.json), and [independent checks](checks/verify.py).

```sh
python3 checks/verify.py
python3 checks/recover.py checks/example.json
python3 lean/scripts/check_sources.py
```

The decoder outputs rate parameters, the unknown group count, and an exact finite-support polynomial certificate with algebraic residue formulas for every group multiplicity. Numerical root isolation, full finite-sample uncertainty calibration and a program-refinement proof are not claimed.

## Formal status

**Source-reviewed, uncompiled Lean drafts.** No Lean elaboration, compilation, kernel replay, runtime axiom audit, Comparator or NanoDa execution was performed. The proof library and Solution contain no `sorry`, `admit`, or newly declared axioms. Challenge proof holes are intentional. Each numbered paper statement has matching formal targets.

The formal model is the actual finite conditional-label sums for stars, paths, wedges and cycles. The ordinary conditional-independence interpretation as observed motif expectations is spelled out in the paper; a probability-space construction and Python software correctness are not separately mechanized. `SameFourData` means equality of observable finite moments, not equality of parameters. The atomic proof allows an arbitrary competing support and class count.

The package is prepared for Palomar submission review. No external submission or acceptance is claimed.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex / GPT-6 Astra Pro produced and cross-reviewed the research, Lean drafts and manuscript. Earlier literature is credited in the paper. Apache-2.0; see `LICENSE`.
